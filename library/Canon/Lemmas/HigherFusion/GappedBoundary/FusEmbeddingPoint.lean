/-
`Fus` has no full embedding in a point.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.HigherCat.FullyDualizablePart
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.HigherCat.TwoFold.EquivalentObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation
import Canon.Lemmas.HigherFusion.GappedBoundary.FullSub
import Canon.Lemmas.TensorCat.ZeroBimodule

/-!
# An embedding of `Fus` in a point would make all bimodule categories equivalent

A full embedding is an equivalence on the 2-categories of 1-morphisms. If the fully dualizable
part has a single simplex in every degree of every level, any two 1-morphisms of `Fus` between
two objects are therefore equivalent, so bimodule categories labelling them are equivalent. The
regular and the zero bimodule category of a fusion category are not, so `Fus` has no full
embedding in the point.

## Main results

* `HigherFusion.FdPart.isTerminal_part_of_point`: a part of the point has terminal levels.
* `HigherFusion.FusEmbedding.nonempty_equivalence_of_isTerminal_part`: the bimodule categories
  are then equivalent.
* `HigherFusion.isEmpty_equivalence_regular_zero`: the regular bimodule category of a category
  with nonzero unit is not equivalent to the zero one.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat CobordismLow.DualLink

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

universe u

namespace HigherFusion

/-- The regular bimodule category of a category whose unit object is not zero is not equivalent
to the zero bimodule category. -/
theorem isEmpty_equivalence_regular_zero {k : Type u} [Field k]
    {Φ : FinTensorCat.{u, u, u + 1} k} (hΦ : ¬ IsZero (𝟙_ Φ.carrier)) :
    IsEmpty (Bicategory.Equivalence (FinBimodCat.regular Φ) (FinBimodCat.zero Φ Φ)) := by
  refine ⟨fun e => hΦ ?_⟩
  have := e.inv.isRightExactLinear.1
  have hz : IsZero ((e.hom ≫ e.inv).toFunctor.obj (𝟙_ Φ.carrier)) :=
    e.inv.toFunctor.map_isZero (FinBimodCat.zero_isZero (e.hom.toFunctor.obj (𝟙_ Φ.carrier)))
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h := congrArg (fun t => t.1.app (𝟙_ Φ.carrier)) e.unit.hom_inv_id
  exact h.symm.trans ((congrArg (· ≫ _) (hz.eq_of_tgt _ 0)).trans zero_comp)

variable {n : ℕ}

/-- A Dwyer–Kan equivalence from a fold Segal space to a diagram of points makes any two objects
of the source equivalent. -/
theorem isEquivalentObj_of_isDwyerKanEquivalence_isTerminal :
    ∀ {n : ℕ} {X T : NUpleSimplicialSpace.{u} n} (f : X ⟶ T), IsNFoldSegal X →
      (∀ K, Nonempty (IsTerminal (T.obj K))) → IsDwyerKanEquivalence f →
      ∀ x y : X.Obj, IsEquivalentObj X x y
  | 0, X, T, f, _, hT, hf, x, y => by
    obtain ⟨h⟩ := hT (op (zeroIndex 0))
    have := subsingleton_vertices_of_isTerminal h
    exact (IsWeakEquivalence.bijective_mapπ₀ hf).1 (congrArg SSet.π₀.mk (Subsingleton.elim _ _))
  | n + 1, X, T, f, hX, hT, hf, x, y => by
    have hT' := fun a b => nonempty_isTerminal_homSpace_obj T hT a b
    have hne : ∀ a b : X.Obj, Nonempty (X.homSpace a b).Obj := by
      intro a b
      obtain ⟨r⟩ := nonempty_obj_of_isTerminal _ (hT' (objMap f a) (objMap f b))
      cases n with
      | zero =>
        obtain ⟨c, -⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hf.2 a b)).2 (SSet.π₀.mk r)
        obtain ⟨p, -⟩ := SSet.π₀.mk_surjective c
        exact ⟨p⟩
      | succ n =>
        obtain ⟨p, -⟩ := (hf.2 a b).1 r
        exact ⟨p⟩
    have hq : ∀ (a b : X.Obj) (p q : Quot (IsEquivalentObj (X.homSpace a b))), p = q :=
      fun a b p q => Quot.induction_on₂ p q fun p q =>
        Quot.sound (isEquivalentObj_of_isDwyerKanEquivalence_isTerminal _ (hX.homSpace a b)
          (hT' _ _) (hf.2 a b) p q)
    have hwit : ∀ a b : X.Obj, Nonempty (X.compSpace a b a).Obj := fun a b => by
      obtain ⟨p⟩ := hne a b
      obtain ⟨q⟩ := hne b a
      obtain ⟨w, ⟨t, -⟩, -⟩ := SegalComposition.existsUnique
        (CellSeparation.isSegalSpace_zeroSlice hX)
        (x := X.objZero a) (y := X.objZero b) (z := X.objZero a) (SSet.π₀.mk p) (SSet.π₀.mk q)
      exact ⟨t⟩
    obtain ⟨p⟩ := hne x y
    obtain ⟨q⟩ := hne y x
    obtain ⟨t⟩ := hwit x y
    obtain ⟨t'⟩ := hwit y x
    exact ⟨Quot.mk _ p, Quot.mk _ q, ⟨t, hq _ _ _ _, hq _ _ _ _, hq _ _ _ _⟩,
      t', hq _ _ _ _, hq _ _ _ _, hq _ _ _ _⟩

/-- Whether the homotopy fibre of a map of Kan complexes has one path component does not depend
on the base point within its path component. -/
theorem subsingleton_π₀_hoPullback {X Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Z]
    (f : X ⟶ Z) {g g' : Δ[0] ⟶ Z}
    (h : SSet.π₀.mk (SSet.yonedaEquiv g) = SSet.π₀.mk (SSet.yonedaEquiv g'))
    (hs : Subsingleton (SSet.π₀ (hoPullback f g))) :
    Subsingleton (SSet.π₀ (hoPullback f g')) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  refine (hoPullback.pathEquiv f (SSet.yonedaEquiv.symm e.edge) (g₀ := g) (g₁ := g') ?_
    ?_).symm.subsingleton
  · rw [Category.comp_id, intervalVertex_zero_comp_edge, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  · rw [Category.comp_id, intervalVertex_one_comp_edge, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]

/-- An arrow between images under a levelwise inclusion of path components that lies in it as a
cell lifts to an arrow. -/
theorem exists_homSpaceMapOfEq_eq {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap f x = y) (hx' : objMap f x' = y')
    (hf : ∀ M, IsComponentInclusion (f.app M)) (r : (Y.homSpace y y').Obj)
    (hr : objMap (homSpaceArrow _ y y') r ∈
      Set.range (objMap ((curryMap f).app (op ⦋1⦌)))) :
    ∃ s : (X.homSpace x x').Obj, objMap (homSpaceMapOfEq f hx hx') s = r := by
  obtain ⟨a, ha⟩ := hr
  dsimp only [objMap, homSpaceMapOfEq, hoPullbackFunctor.map, curryMap]
  generalize_proofs p₁ p₂ p₃
  exact FullSub.mem_range_hoPullback_map (ef := p₁) (eg := p₂) (hf _) (.of_isIso (𝟙 _))
    ((hf _).tensorHom (hf _)) r ⟨a, ha⟩ ⟨_, rfl⟩

/-- Whether the space of arrows between two objects has one path component depends only on their
path components. -/
theorem subsingleton_π₀_homSpace {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x x' y y' : X.Obj}
    (h : SSet.π₀.mk y = SSet.π₀.mk x) (h' : SSet.π₀.mk y' = SSet.π₀.mk x')
    (hs : Subsingleton (SSet.π₀ ((X.homSpace y y').obj (op (zeroIndex n))))) :
    Subsingleton (SSet.π₀ ((X.homSpace x x').obj (op (zeroIndex n)))) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op (zeroIndex n))) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op (zeroIndex n))) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op (zeroIndex n))) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op (zeroIndex n))) _
  refine subsingleton_π₀_hoPullback _ ?_ hs
  let z := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  have hg : ∀ a b : X.Obj, SSet.yonedaEquiv
      ((lift (X.objPoint a) (X.objPoint b)).app (op (zeroIndex n))) =
      ((X.map z.op).app (op ⦋0⦌) a, (X.map z.op).app (op ⦋0⦌) b) := fun a b =>
    Prod.ext (SSet.yonedaEquiv_const ((X.map z.op).app (op ⦋0⦌) a))
      (SSet.yonedaEquiv_const ((X.map z.op).app (op ⦋0⦌) b))
  rw [hg, hg]
  exact π₀_mk_prod_eq (congrArg (SSet.mapπ₀ (X.map z.op)) h)
    (congrArg (SSet.mapπ₀ (X.map z.op)) h')

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A fully dualizable part of the point with an object has terminal levels over `⟨1⟩`. -/
theorem FdPart.isTerminal_part_of_point
    (Q : FdPart ((gammaConst.{0} 3).obj (AddCommMonCat.of PUnit.{1})))
    (x : (Q.part.obj (1 : ℕ)).Obj) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((Q.part.obj (1 : ℕ)).obj K)) := by
  have : Mono Q.partι := Q.isPart.2.1.mono
  have : Mono (((Q.partι.app (1 : ℕ)).app K)) := inferInstance
  have hs : ∀ L, Subsingleton (((Q.part.obj (1 : ℕ)).obj K).obj L) := fun L => by
    have hm : Mono (((Q.partι.app (1 : ℕ)).app K).app L) := inferInstance
    have : Subsingleton ((((gammaConst.{0} 3).obj (AddCommMonCat.of PUnit.{1})).obj
        (1 : ℕ)).obj K |>.obj L) := inferInstanceAs (Subsingleton (Fin 1 → PUnit.{1}))
    exact ((mono_iff_injective _).1 hm).subsingleton
  refine ⟨IsTerminal.ofUniqueHom (fun W => SSet.const
    (((Q.part.obj (1 : ℕ)).map (toZero K.unop).op).app (op ⦋0⦌) x)) fun W m => ?_⟩
  ext L w
  exact (hs L).elim _ _

/-- In an embedding of `Fus` in a part with terminal levels any two bimodule categories that
label 1-morphisms of `Fus` are equivalent. The sub-functor is taken to include path components,
which holds as its classes are closed under equivalence. -/
theorem FusEmbedding.nonempty_equivalence_of_isTerminal_part (E : FusEmbedding C)
    (hD : ∀ K, Nonempty (IsTerminal ((E.part.obj (1 : ℕ)).obj K)))
    (hι : ∀ K, IsComponentInclusion (((fusGamma.ι E.pres).app (1 : ℕ)).app K))
    {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M N : FinBimodCat ℂ Φ Ψ}
    {x x' : ((fusGamma E.pres).obj (1 : ℕ)).Obj}
    (hx : objMap ((fusGamma.ι E.pres).app (1 : ℕ)) x = E.pres.obj Φ)
    (hx' : objMap ((fusGamma.ι E.pres).app (1 : ℕ)) x' = E.pres.obj Ψ)
    (hM : ∃ f, objMap ((curryMap ((fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌)) f =
      objMap (homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ)) (E.pres.one M))
    (hN : ∃ f, objMap ((curryMap ((fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌)) f =
      objMap (homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ)) (E.pres.one N)) :
    Nonempty (Bicategory.Equivalence M N) := by
  have hX : IsCompleteNFoldSegal (E.model.obj (1 : ℕ)) := E.model_complete.2 _
  have hA : IsCompleteNFoldSegal (E.tc.obj (1 : ℕ)) := E.pres.monoidal.2 _
  have kX : ∀ K, SSet.KanComplex ((E.model.obj (1 : ℕ)).obj K) := fun K => hX.2.1 K.unop
  have kA : ∀ K, SSet.KanComplex ((E.tc.obj (1 : ℕ)).obj K) := fun K => hA.2.1 K.unop
  have kB : ∀ K, SSet.KanComplex (((fusGamma E.pres).obj (1 : ℕ)).obj K) := fun K =>
    have := kA K
    (hι K).kanComplex
  have hw : ∀ K, IsWeakEquivalence ((E.toFus.app (1 : ℕ)).app K) := E.toFus_weakEquivalence _
  -- in the model any two arrows between two objects lie in one path component
  have hmodel : ∀ y y' : (E.model.obj (1 : ℕ)).Obj, Subsingleton
      (SSet.π₀ (((E.model.obj (1 : ℕ)).homSpace y y').obj (op (zeroIndex 2)))) := fun y y' => by
    have hh : IsHybrid 0 ((E.model.obj (1 : ℕ)).homSpace y y') := IsHybrid.homSpace (m := 0)
      ⟨hX.1, hX.2.1, fun i _ => hX.2.2 i, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ y y'
    refine ⟨fun c c' => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨a', rfl⟩ := SSet.π₀.mk_surjective c'
    exact (TwoFold.isEquivalentObj_iff_π₀_mk_eq
      ⟨hh.1, hh.2.1, fun i => hh.2.2.1 i (Nat.zero_le _)⟩ a a').1
      (isEquivalentObj_of_isDwyerKanEquivalence_isTerminal _ hh.1
        (nonempty_isTerminal_homSpace_obj _ hD _ _) (E.fullyFaithful y y') a a')
  -- hence in `Fus` too
  obtain ⟨c, hc⟩ := (hw (op (zeroIndex 3))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨c', hc'⟩ := (hw (op (zeroIndex 3))).bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨y', rfl⟩ := SSet.π₀.mk_surjective c'
  rw [SSet.mapπ₀_mk] at hc hc'
  have hfus : Subsingleton
      (SSet.π₀ ((((fusGamma E.pres).obj (1 : ℕ)).homSpace x x').obj (op (zeroIndex 2)))) :=
    subsingleton_π₀_homSpace kB hc hc'
      (@Function.Surjective.subsingleton _ _ _ (hmodel y y')
        (isWeakEquivalence_homSpaceMapOfEq_app (E.toFus.app (1 : ℕ)) (x := y) (x' := y') rfl rfl
          kX kB hw (op (zeroIndex 2))).bijective_mapπ₀.2)
  -- the labels lift to `Fus`
  have hlift : ∀ (R : FinBimodCat ℂ Φ Ψ),
      (∃ f, objMap ((curryMap ((fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌)) f =
        objMap (homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ)) (E.pres.one R)) →
      ∃ r : (((fusGamma E.pres).obj (1 : ℕ)).homSpace x x').Obj,
        objMap (homSpaceMapOfEq ((fusGamma.ι E.pres).app (1 : ℕ)) hx hx') r = E.pres.one R :=
    fun R h => exists_homSpaceMapOfEq_eq _ hx hx' hι _ h
  obtain ⟨m, hm⟩ := hlift M hM
  obtain ⟨m', hm'⟩ := hlift N hN
  refine E.pres.one_equiv_iff.1 (isEquivalentObj_of_nonempty_edge _ ?_)
  have : SSet.KanComplex ((oneHom (E.tc.obj (1 : ℕ)) (E.pres.obj Φ) (E.pres.obj Ψ)).obj
      (op (zeroIndex 2))) :=
    kanComplex_homSpace_obj kA _ _ _
  refine nonempty_edge_of_π₀_mk_eq _ ?_
  rw [← hm, ← hm']
  exact congrArg (SSet.mapπ₀ ((homSpaceMapOfEq ((fusGamma.ι E.pres).app (1 : ℕ)) hx hx').app _))
    (hfus.elim (SSet.π₀.mk m) (SSet.π₀.mk m'))

end HigherFusion
