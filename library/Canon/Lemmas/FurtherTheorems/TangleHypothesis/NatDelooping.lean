import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal

/-!
# The `n`-fold delooping of the natural numbers

The natural numbers under addition are a commutative monoid, so they have an `n`-fold delooping
for every `n`: a higher category with one morphism in each dimension below `n` and the natural
numbers as its `n`-morphisms.  It is complete, because zero is the only natural number with a
negative, and it has adjoints, because all its morphisms below dimension `n` are identities.  For
`n ≥ 1` it is not an `∞`-groupoid.

## Main definitions

* `FurtherTheorems.TangleHypothesis.natDelooping n`: the delooping.

## Main results

* `FurtherTheorems.TangleHypothesis.isCompleteNFoldSegal_natDelooping`
* `FurtherTheorems.TangleHypothesis.hasAdjoints_natDelooping`
* `FurtherTheorems.TangleHypothesis.not_isEssentiallyConstant_natDelooping`
-/

open CategoryTheory Simplicial Opposite HigherCat InfinityCat

namespace FurtherTheorems.TangleHypothesis

/-- A strict Segal simplicial set is complete when, in every triangle whose long edge is
degenerate, the first edge is degenerate. -/
theorem isCompleteSegalSpace_of_degenerate (Y : SSet.{0}) [Y.IsStrictSegal]
    (h : ∀ t : Y _⦋2⦌, (∃ v, Y.σ (0 : Fin 1) v = Y.δ 1 t) → ∃ v, Y.σ (0 : Fin 1) v = Y.δ 2 t) :
    IsCompleteSegalSpace (Y ⋙ discrete) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible Y).2
    ⟨inferInstance, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨⟨g, ⟨c⟩⟩, -⟩ := (isInvertible_comp_discrete_iff_exists_compStruct Y e).1 he
    obtain ⟨v, hv⟩ := h c.simplex ⟨_, c.d₁.symm⟩
    exact ⟨v, hv.trans c.d₂⟩
  · rintro ⟨v, rfl⟩
    exact isInvertible_degenerate (X := Y ⋙ discrete) v

/-- The `n`-fold delooping of the natural numbers under addition. -/
abbrev natDelooping (n : ℕ) : NUpleSimplicialSpace.{0} n :=
  underlyingEm n ((gammaConst 0).obj (AddCommMonCat.of ℕ))

variable {n : ℕ} {A : Type} [SmallCategory A]

/-- The tuples of natural numbers numbered by the cells of the multi-indices that a functor `Q`
takes as values. -/
def cellTuples (Q : A ⥤ (Fin n → SimplexCategory)) : Aᵒᵖ ⥤ Type :=
  ((Q ⋙ headIndex n 0 ⋙ DeltaN.lift.{0} n).op ⋙ DeltaN.cut.{0} n ⋙ FinPtd.toGamma.{0}) ⋙
    gammaSet.obj (AddCommMonCat.of ℕ)

/-- Along a functor to multi-indices, the delooping is the diagram of discrete simplicial sets on
the tuples of natural numbers. -/
def compNatDeloopingIso (Q : A ⥤ (Fin n → SimplexCategory)) :
    Q.op ⋙ natDelooping n ≅ cellTuples Q ⋙ discrete :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- The tuple of zeros. -/
def zeroTuple (Q : A ⥤ (Fin n → SimplexCategory)) (a : Aᵒᵖ) : (cellTuples Q).obj a :=
  fun _ => (0 : ℕ)

/-- The structure maps keep the tuple of zeros. -/
theorem map_zeroTuple (Q : A ⥤ (Fin n → SimplexCategory)) {a b : Aᵒᵖ} (f : a ⟶ b) :
    (cellTuples Q).map f (zeroTuple Q a) = zeroTuple Q b := by
  refine funext fun j => ?_
  change gammaPush (M := ℕ) _ (fun _ => 0) j = 0
  exact Finset.sum_eq_zero fun _ _ => ite_self _

/-- A tuple of natural numbers is zero when its push-forward along a map that sends nothing to the
base point is zero. -/
theorem eq_zero_of_gammaPush {a b : ℕ} (φ : Fin a → Option (Fin b)) (hφ : ∀ i, φ i ≠ none)
    (t : Fin a → ℕ) (h : gammaPush (FinPtd.gammaHom φ).hom.toFun t = 0) : t = 0 := by
  funext i
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hφ i)
  have h1 := congrFun h j
  rw [gammaPush, Pi.zero_apply, Finset.sum_eq_zero_iff] at h1
  have h2 := h1 i (Finset.mem_univ i)
  rwa [if_pos ((FinPtd.gammaHom_succ φ i).trans (by rw [hj]; rfl))] at h2

/-- The delooping is an `n`-monoidal category in delooped form. -/
theorem isKMonoidal_natDelooping (n : ℕ) : IsKMonoidal n 0 (natDelooping n) :=
  underlyingEm.isKMonoidal n (isSymmetricMonoidalComplete_gammaConst 0 ℕ)

/-- The delooping is complete in every direction. -/
theorem satisfiesCSS_natDelooping (i : Fin n) : SatisfiesCSS (natDelooping n) i := by
  intro K
  generalize zeroAfter i K = K'
  have hS : IsSegalSpace ((natDelooping n).slice i K') := (isKMonoidal_natDelooping n).1.1.1 i K'
  let Q : SimplexCategory ⥤ (Fin n → SimplexCategory) := sliceFunctor i K'
  have hY : (show SSet.{0} from cellTuples Q).IsStrictSegal :=
    (isSegalSpace_comp_discrete_iff_isStrictSegal (cellTuples Q)).1
      (hS.of_iso (compNatDeloopingIso Q))
  refine IsCompleteSegalSpace.of_iso (compNatDeloopingIso Q).symm
    (isCompleteSegalSpace_of_degenerate (cellTuples Q) ?_)
  rintro t ⟨v, hv⟩
  have hi : Q ⋙ Pi.eval _ i = 𝟭 SimplexCategory := by
    simp only [Q]
    rw [sliceFunctor, Functor.pi'_eval, if_pos rfl]
  have h0 : v = zeroTuple Q (op ⦋0⦌) := by
    have : DeltaN.numCells ((headIndex n 0).obj (Q.obj ⦋0⦌)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (congrArg SimplexCategory.len (Functor.congr_obj hi ⦋0⦌))
    exact funext fun j => (Fin.cast this j).elim0
  have ht : t = zeroTuple Q (op ⦋2⦌) := by
    refine eq_zero_of_gammaPush ((DeltaN.cut.{0} n).map
      ((DeltaN.lift.{0} n).map ((headIndex n 0).map (Q.map (SimplexCategory.δ (n := 1) 1)))).op)
        (fun c => DeltaN.cut_map_ne_none_of_isActive (fun a => ?_) c) t ?_
    · by_cases ha : a = i
      · subst ha
        have h1 := val_map_of_comp_eval_eq_id hi (SimplexCategory.δ (n := 1) 1)
        have h2 : ∀ x : SimplexCategory, (Q.obj x a).len = x.len := fun x =>
          congrArg SimplexCategory.len (Functor.congr_obj hi x)
        have e0 : ∀ y : Fin 2, (y : ℕ) = 0 →
            ((SimplexCategory.δ (n := 1) 1).toOrderHom y : ℕ) = 0 := by decide
        have e1 : ∀ y : Fin 2, (y : ℕ) = 1 →
            ((SimplexCategory.δ (n := 1) 1).toOrderHom y : ℕ) = 2 := by decide
        exact ⟨Fin.ext ((h1 _).trans (e0 _ rfl)),
          Fin.ext ((h1 _).trans ((e1 _ (h2 ⦋1⦌)).trans (h2 ⦋2⦌).symm))⟩
      · have hc : Q ⋙ Pi.eval _ a = (Functor.const _).obj (K' a) := by
          simp only [Q]
          rw [sliceFunctor, Functor.pi'_eval, if_neg ha]
        have h1 := val_map_of_comp_eval_eq_const hc (SimplexCategory.δ (n := 1) 1)
        have h2 : ∀ x : SimplexCategory, (Q.obj x a).len = (K' a).len := fun x =>
          congrArg SimplexCategory.len (Functor.congr_obj hc x)
        exact ⟨Fin.ext (h1 _), Fin.ext ((h1 _).trans ((h2 ⦋1⦌).trans (h2 ⦋2⦌).symm))⟩
    · refine hv.symm.trans ?_
      rw [h0]
      exact map_zeroTuple Q _
  subst ht
  exact ⟨zeroTuple Q _, (map_zeroTuple Q _).trans (map_zeroTuple Q _).symm⟩

/-- The delooping is a complete `n`-fold Segal space, a model of an `(∞,n)`-category. -/
theorem isCompleteNFoldSegal_natDelooping (n : ℕ) : IsCompleteNFoldSegal (natDelooping n) :=
  ⟨(isKMonoidal_natDelooping n).1.1, (isKMonoidal_natDelooping n).1.2.1,
    satisfiesCSS_natDelooping⟩

/-- The delooping has at most one cell over a multi-index with an entry `⦋0⦌`. -/
theorem subsingleton_natDelooping (K : Fin n → SimplexCategory) (i : Fin n) (h : K i = ⦋0⦌) :
    Subsingleton (((natDelooping n).obj (op K)) _⦋0⦌) := by
  have h0 : DeltaN.numCells ((headIndex n 0).obj K) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (congrArg SimplexCategory.len h)
  exact ⟨fun a b => funext fun j => (Fin.cast h0 j).elim0⟩

/-- The delooping has adjoints: all its morphisms below dimension `n` are identities. -/
theorem hasAdjoints_natDelooping (n : ℕ) : HasAdjoints (natDelooping n) := by
  intro j hj hjn f
  have hsub : Subsingleton (((((natDelooping n).cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌) := by
    refine subsingleton_natDelooping ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)) ⟨j, hjn⟩ ?_
    have e : cellIndexFunctor j n ⋙ Pi.eval _ (⟨j, hjn⟩ : Fin n) =
        CategoryTheory.Prod.snd _ _ := by
      rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by simp), if_neg (by simp),
        if_pos (by simp)]
    exact Functor.congr_obj e (⦋1⦌, ⦋0⦌)
  let x := ((((natDelooping n).cells j).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f
  have h : AdmitsAdjoints.IsAdjointPair ((natDelooping n).cells j)
      (degenerateSimplex _ 1 x) (degenerateSimplex _ 1 x) :=
    exists_simplex_edges_degenerateSimplex _ x (unitCounitCell_degenerateSimplex x) 1 2 2 3
  rw [Subsingleton.elim f (degenerateSimplex _ 1 x)]
  exact ⟨⟨_, h⟩, _, h⟩

/-- A point of a pointed set with the number of a point other than the base point is this
point. -/
theorem eq_some_of_elim {b : ℕ} {o : Option (Fin b)} {j : Fin b}
    (h : (o.elim 0 Fin.succ : Fin (b + 1)) = j.succ) : o = some j := by
  cases o with
  | none => exact absurd h (Fin.succ_ne_zero j).symm
  | some x => exact congrArg some (Fin.succ_injective _ h)

/-- Along a morphism of multi-indices that is constant in one direction, every cell of the
delooping becomes the tuple of zeros. -/
theorem map_eq_zeroTuple {l K : Fin n → SimplexCategory} (f : l ⟶ K) {i : Fin n}
    {c : Fin ((K i).len + 1)} (hf : f i = (l i).const (K i) c)
    (x : (cellTuples (𝟭 (Fin n → SimplexCategory))).obj (op K)) :
    (cellTuples (𝟭 (Fin n → SimplexCategory))).map f.op x = zeroTuple _ (op l) := by
  refine funext fun d => ?_
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv ((headIndex n 0).obj l)).surjective d
  change gammaPush (M := ℕ) (FinPtd.gammaHom ((DeltaN.cut.{0} n).map
    ((DeltaN.lift.{0} n).map ((headIndex n 0).map f)).op)).hom.toFun x _ = 0
  refine Finset.sum_eq_zero fun b _ => if_neg fun h => ?_
  obtain ⟨b, rfl⟩ := (DeltaN.cellEquiv ((headIndex n 0).obj K)).surjective b
  have h1 := (DeltaN.cut_map_eq_some_iff _ b d).1
    (eq_some_of_elim ((FinPtd.gammaHom_succ _ _).symm.trans h)) i
  have h2 : ∀ y, (f i).toOrderHom y = c := fun y => congrArg (fun g => g.toOrderHom y) hf
  have h3 : (b i).succ ≤ (b i).castSucc :=
    (h1.2.trans_eq ((h2 _).trans (h2 _).symm)).trans h1.1
  exact absurd h3 (not_le.2 Fin.castSucc_lt_succ)

/-- The tuple of ones is not the tuple of zeros over the multi-index `(1, …, 1)`. -/
theorem oneTuple_ne_zeroTuple (n : ℕ) :
    (fun _ => (1 : ℕ) : (cellTuples (𝟭 (Fin n → SimplexCategory))).obj (op fun _ => ⦋1⦌)) ≠
      zeroTuple _ _ := fun h =>
  absurd (congrFun h (DeltaN.cellEquiv _ fun _ => (0 : Fin 1))) one_ne_zero

/-- For `n ≥ 1` the delooping is not an `∞`-groupoid: the number one is an `n`-morphism that is not
an identity. -/
theorem not_isEssentiallyConstant_natDelooping (hn : 0 < n) :
    ¬ IsEssentiallyConstant (natDelooping n) := by
  intro h
  obtain ⟨c, hc⟩ := ((isWeakEquivalence_discrete_map_iff
    ((cellTuples (𝟭 (Fin n → SimplexCategory))).map (toZero fun _ => ⦋1⦌).op)).1
      (h fun _ => ⦋1⦌)).2 fun _ => (1 : ℕ)
  exact oneTuple_ne_zeroTuple n (hc.symm.trans
    (map_eq_zeroTuple (toZero fun _ => ⦋1⦌) (i := ⟨0, hn⟩) (c := 0) rfl c))

end FurtherTheorems.TangleHypothesis
