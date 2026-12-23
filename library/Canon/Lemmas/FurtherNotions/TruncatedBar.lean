import Canon.Lemmas.FactorizationHomology.GapConfiguration
import Canon.Lemmas.FurtherNotions.EdgeWeights
import Canon.Lemmas.FurtherNotions.FormalSums.Manifolds
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The bar construction of chains cut off at degree one

Let a contractible space be cut at a level set of a function. Its chains are the colimit of those of
the preimages of the disc-like subsets of `[-1, 1]` with both ends, which is the two-sided bar
construction. They are not the colimit over the subsets with at most two gaps, the simplices of
dimension at most one: for a sum of two points the three ways to place one gap and the three ways
to place two gaps form a loop, which a weight in `{1, -1}` detects.

## Main definitions and results

* `FurtherNotions.TruncatedBar.fewGaps`: the disc-like subsets with both ends and at most two gaps.
* `FurtherNotions.TruncatedBar.weights`: the weights on the chains of subsets with a formal sum of
  simplices.
* `FurtherNotions.TruncatedBar.not_isColimitCocone`
-/

open CategoryTheory Simplicial SimplicialCategory Opposite CoherentNerve InfinityCat SSet
  SatakeTheory.AnimatedEquivalence
open FactorizationHomology.Bridge (EndsDisc GapData)
open FactorizationHomology.IntervalOp (Disc gapDegree)
open Limits (Cocone)
open Set (Icc Ioo range)

noncomputable section

namespace FurtherNotions.TruncatedBar

section Weights

variable {Y Z : TopCat.{0}} {d d' : SimplexCategoryᵒᵖ}

/-- The sum of the coefficients of the simplices with first vertex in a subset. -/
def count (L : Set Y) (z : (chainsKan.obj Y).obj.obj d) : ℤ :=
  Finsupp.linearCombination ℤ
    (fun σ => L.indicator (1 : Y → ℤ) (Y.toSSetObjEquiv d σ (stdSimplex.vertex 0)))
    (z : (TopCat.toSSet.obj Y).obj d →₀ ℤ)

/-- The number of simplices in a part that is open and closed is the same after faces and
degeneracies. -/
theorem count_map {L : Set Y} (hL : IsClopen L) (θ : d ⟶ d') (z : (chainsKan.obj Y).obj.obj d) :
    count L ((chainsKan.obj Y).obj.map θ z) = count L z := by
  refine (Finsupp.linearCombination_mapDomain ..).trans ?_
  refine congrArg (fun v => Finsupp.linearCombination ℤ v _) (funext fun σ => ?_)
  refine (congrArg (L.indicator (1 : Y → ℤ))
    (TopCat.toSSetObjEquiv_naturality_apply θ.unop σ _)).trans ?_
  exact ((LocallyConstant.charFn ℤ hL).comap (Y.toSSetObjEquiv d σ)).apply_eq_of_preconnectedSpace
    _ _

/-- The image of a formal sum has as many simplices in a part as the sum has in the preimage of the
part. -/
theorem count_app (f : Y ⟶ Z) (L : Set Z) (z : (chainsKan.obj Y).obj.obj d) :
    count L ((chainsKan.map f).hom.app d z) = count (f ⁻¹' L) z :=
  Finsupp.linearCombination_mapDomain ..

/-- The weight of a change of a number: it is `-1` for the change from zero to one. -/
def jump (i j : ℤ) : ℤˣ :=
  if i = 0 ∧ j = 1 then -1 else 1

/-- A number that does not change has the weight `1`. -/
theorem jump_self (i : ℤ) : jump i i = 1 :=
  if_neg fun h => by lia

variable {A : Type} [Category.{0} A] {D : A ⥤ TopCat.{0}} (χ : ∀ a, Set (D.obj a))

/-- The simplices in the part at an object of a chain, counted with coefficients. -/
def countAt (z : (chainValues (D ⋙ chainsKan)).obj d) (i : Fin (d.unop.len + 1)) : ℤ :=
  count (D.map (z.1.map (homOfLE (Fin.zero_le i))) ⁻¹' χ (z.1.obj i)) z.2

/-- Of two successive changes of the part at most one is not trivial. -/
def IsOneStep : Prop :=
  ∀ ⦃a b c : A⦄ (f : a ⟶ b) (g : b ⟶ c),
    D.map f ⁻¹' χ b = χ a ∨ D.map f ⁻¹' χ b = D.map (f ≫ g) ⁻¹' χ c

variable {χ}

/-- Of two successive changes of the number of simplices at most one is not trivial. -/
theorem countAt_eq_or_eq (h : IsOneStep χ) (z : (chainValues (D ⋙ chainsKan)).obj d)
    {i j k : Fin (d.unop.len + 1)} (f : i ⟶ j) (g : j ⟶ k) :
    countAt χ z j = countAt χ z i ∨ countAt χ z j = countAt χ z k := by
  have e {i j : Fin (d.unop.len + 1)} (f : i ⟶ j) :
      D.map (z.1.map (homOfLE (Fin.zero_le i))) ⁻¹' (D.map (z.1.map f) ⁻¹' χ (z.1.obj j)) =
        D.map (z.1.map (homOfLE (Fin.zero_le j))) ⁻¹' χ (z.1.obj j) := by
    rw [← Set.preimage_comp, ← Subsingleton.elim (homOfLE (Fin.zero_le i) ≫ f)
      (homOfLE (Fin.zero_le j)), Functor.map_comp, Functor.map_comp]
    rfl
  refine (h (z.1.map f) (z.1.map g)).imp (fun t => ?_) fun t => ?_
  · exact congrArg (fun L => count L z.2) ((e f).symm.trans (congrArg (_ ⁻¹' ·) t))
  · rw [← Functor.map_comp] at t
    exact congrArg (fun L => count L z.2) ((e f).symm.trans ((congrArg (_ ⁻¹' ·) t).trans (e _)))

/-- Along a face or a degeneracy of a chain the numbers of simplices are those at the objects of the
chain. -/
theorem countAt_map (hχ : ∀ a, IsClopen (χ a)) (θ : d ⟶ d')
    (z : (chainValues (D ⋙ chainsKan)).obj d) (i : Fin (d'.unop.len + 1)) :
    countAt χ ((chainValues (D ⋙ chainsKan)).map θ z) i = countAt χ z (θ.unop.toOrderHom i) := by
  let a : (0 : Fin (d.unop.len + 1)) ⟶ θ.unop.toOrderHom 0 := homOfLE (Fin.zero_le _)
  let b : θ.unop.toOrderHom 0 ⟶ θ.unop.toOrderHom i :=
    homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le i))
  refine (count_app (D.map (z.1.map a)) _ _).trans ((count_map ?_ θ z.2).trans
    (congrArg (fun L => count L z.2) ?_))
  · exact ((hχ _).preimage (D.map _).hom.continuous).preimage (D.map _).hom.continuous
  · change D.map (z.1.map a) ⁻¹' (D.map (z.1.map b) ⁻¹' χ _) = D.map (z.1.map (a ≫ b)) ⁻¹' χ _
    rw [← Set.preimage_comp, Functor.map_comp, Functor.map_comp]
    rfl

/-- The weights of the edges of a simplex. -/
def weightFunctor (h : IsOneStep χ) (z : (chainValues (D ⋙ chainsKan)).obj d) :
    Fin (d.unop.len + 1) ⥤ SingleObj ℤˣ where
  obj _ := SingleObj.star ℤˣ
  map {i j} _ := jump (countAt χ z i) (countAt χ z j)
  map_id i := jump_self _
  map_comp {i j k} f g := by
    change jump _ _ = jump (countAt χ z j) _ * jump _ (countAt χ z j)
    rcases countAt_eq_or_eq h z f g with e | e
    · rw [e, jump_self, mul_one]
    · rw [e, jump_self, one_mul]

/-- The weights of a face or a degeneracy are those of its edges in the simplex. -/
theorem weightFunctor_map (hχ : ∀ a, IsClopen (χ a)) (h : IsOneStep χ) (θ : d ⟶ d')
    (z : (chainValues (D ⋙ chainsKan)).obj d) :
    weightFunctor h ((chainValues (D ⋙ chainsKan)).map θ z) =
      θ.unop.toOrderHom.monotone.functor ⋙ weightFunctor h z := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  change jump (countAt χ _ i) (countAt χ _ j) = jump (countAt χ z _) (countAt χ z _)
  exact congrArg₂ jump (countAt_map hχ θ z i) (countAt_map hχ θ z j)

/-- The weights on the chains of `A` with a formal sum of simplices of the space at their first
object. -/
def weights (hχ : ∀ a, IsClopen (χ a)) (h : IsOneStep χ) :
    chainValues (D ⋙ chainsKan) ⟶ nerve (SingleObj ℤˣ) where
  app _ := ↾weightFunctor h
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ (weightFunctor_map hχ h θ)

/-- The weight of an edge is the weight of the change of the number of simplices. -/
theorem weight_weights (hχ : ∀ a, IsClopen (χ a)) (h : IsOneStep χ)
    (y : (chainValues (D ⋙ chainsKan)) _⦋1⦌) :
    EdgeWeights.weight ((weights hχ h).app (op ⦋1⦌) y) = jump (countAt χ y 0) (countAt χ y 1) :=
  rfl

variable {K : Type} [Category.{0} K] {I : K ⥤ A}
  {z : ∀ k, (chainsKan.obj (D.obj (I.obj k))).obj _⦋0⦌}

/-- If formal sums of points go to each other, so do their constant simplices. -/
theorem map_const {k l : K} {f : k ⟶ l}
    (h : (chainsKan.map (D.map (I.map f))).hom.app _ (z k) = z l) (θ : d ⟶ d') :
    (chainsKan.map (D.map (I.map f))).hom.app d' ((chainsKan.obj _).obj.map θ
      ((chainsKan.obj _).obj.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (z k))) =
        (chainsKan.obj _).obj.map (SimplexCategory.const d'.unop ⦋0⦌ 0).op (z l) := by
  rw [← h, ← Functor.map_comp_apply]
  exact NatTrans.naturality_apply (chainsKan.map (D.map (I.map f))).hom _ _

variable (I z) in
/-- Formal sums of points that go to each other give every chain a formal sum of simplices. -/
def sumSection (hz : ∀ ⦃k l⦄ (f : k ⟶ l), (chainsKan.map (D.map (I.map f))).hom.app _ (z k) = z l) :
    nerve K ⟶ chainValues (D ⋙ chainsKan) where
  app d := ↾fun x => ⟨(x : ComposableArrows K _) ⋙ I, (chainsKan.obj _).obj.map
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (z ((x : ComposableArrows K _).obj 0))⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun x => by
    let x' : ComposableArrows K d.unop.len := x
    let f : x'.obj 0 ⟶ x'.obj (θ.unop.toOrderHom 0) := x'.map (homOfLE (Fin.zero_le _))
    exact congrArg (Sigma.mk (β := fun s : ComposableArrows A d'.unop.len =>
      (chainsKan.obj (D.obj (s.obj 0))).obj.obj d') _) (map_const (hz f) θ).symm

/-- On a chain with formal sums of points that go to each other the number of simplices at an object
is that of the sum there. -/
theorem countAt_sumSection (hχ : ∀ a, IsClopen (χ a))
    (hz : ∀ ⦃k l⦄ (f : k ⟶ l), (chainsKan.map (D.map (I.map f))).hom.app _ (z k) = z l)
    (x : ComposableArrows K d.unop.len) (i : Fin (d.unop.len + 1)) :
    countAt χ ((sumSection I z hz).app d x) i = count (χ (I.obj (x.obj i))) (z (x.obj i)) := by
  let f : x.obj 0 ⟶ x.obj i := x.map (homOfLE (Fin.zero_le i))
  refine (count_map ((hχ _).preimage (D.map (I.map f)).hom.continuous) _ _).trans ?_
  exact (count_app (D.map (I.map f)) _ _).symm.trans (congrArg (count _) (hz f))

/-- If the weights of all edges are differences of values at the vertices, so are the weights of the
morphisms between formal sums of points that go to each other. -/
theorem exists_potential_points (hχ : ∀ a, IsClopen (χ a)) (h : IsOneStep χ)
    (hz : ∀ ⦃k l⦄ (f : k ⟶ l), (chainsKan.map (D.map (I.map f))).hom.app _ (z k) = z l)
    (hg : ∃ g : (chainValues (D ⋙ chainsKan)) _⦋0⦌ → ℤˣ, ∀ e : (chainValues (D ⋙ chainsKan)) _⦋1⦌,
      g ((chainValues _).δ 0 e) * EdgeWeights.weight ((weights hχ h).app _ e) =
        g ((chainValues _).δ 1 e)) :
    ∃ g : K → ℤˣ, ∀ ⦃k l : K⦄, (k ⟶ l) → g l * jump (count (χ (I.obj k)) (z k))
      (count (χ (I.obj l)) (z l)) = g k := by
  obtain ⟨g, hg⟩ := hg
  let s := sumSection I z hz
  refine ⟨fun k => g (s.app _ (nerveEquiv.symm k)), fun k l f => ?_⟩
  have e := hg (s.app _ (ComposableArrows.mk₁ f))
  have h₀ := (SSet.δ_naturality_apply s 0 (ComposableArrows.mk₁ f)).symm.trans
    (congrArg (s.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      (nerve K).δ 0 (ComposableArrows.mk₁ f) = nerveEquiv.symm l))
  have h₁ := (SSet.δ_naturality_apply s 1 (ComposableArrows.mk₁ f)).symm.trans
    (congrArg (s.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      (nerve K).δ 1 (ComposableArrows.mk₁ f) = nerveEquiv.symm k))
  rw [h₀, h₁, weight_weights, countAt_sumSection hχ hz, countAt_sumSection hχ hz] at e
  exact e

/-- A formal sum of two points. -/
def pointSum (q : Fin 2 → Y) : (chainsKan.obj Y).obj _⦋0⦌ :=
  (∑ i, Finsupp.single ((Y.toSSetObjEquiv (op ⦋0⦌)).symm (.const _ (q i))) 1 :
    (TopCat.toSSet.obj Y).obj (op ⦋0⦌) →₀ ℤ)

/-- A formal sum of two points has as many simplices in a part as points lie there. -/
theorem count_pointSum (L : Set Y) (q : Fin 2 → Y) :
    count L (pointSum q) = ∑ i, L.indicator (1 : Y → ℤ) (q i) := by
  refine (map_sum (Finsupp.linearCombination ℤ _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (Finsupp.linearCombination_single ..).trans ((one_smul ℤ _).trans ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The image of a formal sum of two points is the formal sum of their images. -/
theorem map_pointSum (g : Y ⟶ Z) (q : Fin 2 → Y) :
    (chainsKan.map g).hom.app _ (pointSum q) = pointSum fun i => g (q i) :=
  (map_sum (Finsupp.lmapDomain ℤ ℤ _) _ _).trans
    (Finset.sum_congr rfl fun _ _ => Finsupp.mapDomain_single)

end Weights

section Gaps

/-- Outside the gaps being below a point of a gap is being below the gap. -/
theorem lt_iff_lt_start {X : GapData} {t r : ℝ} (ht : t ∈ X.outside) {i : Fin (X.deg + 1)}
    (h : X.start i ≤ r) (h' : r ≤ X.stop i) : t < r ↔ t < X.start i :=
  ⟨fun hr => (ht.2 i).resolve_right fun hs => (hr.trans_le h').not_gt hs, fun hs => hs.trans_le h⟩

/-- For at most two gaps, of two successive changes of the part below the first gap at most one is
not trivial. -/
theorem lt_start_eq_or_eq {X Y Z : GapData} (hX : X.deg ≤ 1) (h : X ≤ Y) (h' : Y ≤ Z) :
    (∀ t ∈ X.outside, t < Y.start 0 ↔ t < X.start 0) ∨
      ∀ t ∈ X.outside, t < Y.start 0 ↔ t < Z.start 0 := by
  obtain ⟨i, hi, hi'⟩ := h 0
  obtain ⟨k, hk, hk'⟩ := h' 0
  obtain ⟨j, hj, hj'⟩ := h k
  have hY := (Y.start_le_stop 0).trans hi'
  by_cases h0 : i = 0
  · exact .inl fun t ht => lt_iff_lt_start ht (h0 ▸ hi) (h0 ▸ hY)
  · have hij : i ≤ j := by
      by_contra hlt
      have hY₀ : Y.start 0 ≤ Y.start k := (Fin.zero_le k).eq_or_lt.elim (fun e => e ▸ le_rfl)
        fun hlt => (Y.start_le_stop 0).trans (Y.separated hlt).le
      linarith [X.separated (not_le.1 hlt), Y.start_le_stop k]
    obtain rfl : i = j := by lia
    exact .inr fun t ht => (lt_iff_lt_start ht hi hY).trans (lt_iff_lt_start ht (hj.trans hk)
      ((Z.start_le_stop 0).trans (hk'.trans hj'))).symm

/-- The disc-like subsets of `[-1, 1]` with both ends and at most two gaps. -/
def fewGaps : ObjectProperty (Disc.{0} (Icc (-1 : ℝ) 1)) :=
  fun U => Disc.containsEnds U ∧ gapDegree U.down.1 ≤ 1

/-- Configurations of at most two gaps. -/
abbrev FewGaps : Type :=
  {X : GapData // X.deg ≤ 1}

instance (X Y : fewGaps.FullSubcategory) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => InducedCategory.hom_ext (ULift.ext _ _ (Subsingleton.elim _ _))⟩

/-- The subset with given gaps. -/
def toSubset : FewGaps ⥤ fewGaps.FullSubcategory where
  obj X := ⟨X.1.toDisc.obj, X.1.toDisc.property,
    (congrArg GapData.deg (GapData.data_toDisc.{0} X.1)).trans_le X.2⟩
  map f := ObjectProperty.homMk ⟨⟨GapData.outside_mono (leOfHom f)⟩⟩

/-- The gaps of a subset. -/
def ofSubset : fewGaps.FullSubcategory ⥤ FewGaps where
  obj U := ⟨EndsDisc.data ⟨U.obj, U.property.1⟩, U.property.2⟩
  map {U V} f := homOfLE (EndsDisc.data_mono (U := ⟨U.obj, U.property.1⟩)
    (U' := ⟨V.obj, V.property.1⟩) f.hom.down.down)

/-- A subset is the subset with its gaps. -/
theorem ofSubset_toSubset : ofSubset ⋙ toSubset = 𝟭 fewGaps.FullSubcategory :=
  CategoryTheory.Functor.ext (fun U => ObjectProperty.FullSubcategory.ext
    (congrArg (fun V => V.obj) (GapData.toDisc_data ⟨U.obj, U.property.1⟩)))
      fun _ _ _ => Subsingleton.elim _ _

instance : IsIso (StrictColimit.lowerNerve ofSubset) :=
  StrictColimit.isIso_lowerNerve _ toSubset ofSubset_toSubset
    (CategoryTheory.Functor.ext (fun X => Subtype.ext (GapData.data_toDisc.{0} X.1))
      fun _ _ _ => Subsingleton.elim _ _)

end Gaps

section Pieces

variable {D : Disc.{0} (Icc (-1 : ℝ) 1) ⥤ TopCat.{0}} {c : Cocone D} {f : C(c.pt, ℝ)}

variable (D) in
/-- The diagram on configurations of gaps. -/
abbrev gapDiagram : FewGaps ⥤ TopCat.{0} :=
  toSubset ⋙ fewGaps.ι ⋙ D

variable (c f) in
/-- The part below the first gap. -/
def below (X : FewGaps) : Set ((gapDiagram D).obj X) :=
  {p | f (c.ι.app _ p) < X.1.start 0}

/-- The piece of a configuration of gaps lies over the complement of the gaps. -/
theorem app_mem_outside (hr : ∀ U, range (c.ι.app U) = f ⁻¹' U.down.1) (X : FewGaps)
    (p : (gapDiagram D).obj X) : f (c.ι.app _ p) ∈ X.1.outside :=
  (Set.ext_iff.1 (hr _) _).1 ⟨p, rfl⟩

/-- The part below the first gap is open and closed. -/
theorem isClopen_below (hr : ∀ U, range (c.ι.app U) = f ⁻¹' U.down.1) (X : FewGaps) :
    IsClopen (below c f X) := by
  have hf : Continuous fun p : (gapDiagram D).obj X => f (c.ι.app _ p) :=
    f.continuous.comp (c.ι.app _).hom.continuous
  refine ⟨⟨?_⟩, isOpen_lt hf continuous_const⟩
  have h : (below c f X)ᶜ = {p | X.1.stop 0 < f (c.ι.app _ p)} := Set.ext fun p =>
    ⟨((app_mem_outside hr X p).2 0).resolve_left,
      fun h => ((X.1.start_le_stop 0).trans_lt h).not_gt⟩
  exact h ▸ isOpen_lt continuous_const hf

/-- Of two successive changes of the part below the first gap at most one is not trivial. -/
theorem isOneStep_below (hr : ∀ U, range (c.ι.app U) = f ⁻¹' U.down.1) :
    IsOneStep (below c f) := fun X Y Z a b => by
  have e {X Y : FewGaps} (a : X ⟶ Y) : (gapDiagram D).map a ⁻¹' below c f Y =
      {p | f (c.ι.app _ p) < Y.1.start 0} := Set.ext fun p =>
    iff_of_eq (congrArg (fun q => f q < Y.1.start 0)
      (ConcreteCategory.congr_hom (c.w (fewGaps.ι.map (toSubset.map a))) p))
  rw [e, e]
  exact (lt_start_eq_or_eq X.2 (leOfHom a) (leOfHom b)).imp
    (fun h => Set.ext fun p => h _ (app_mem_outside hr X p))
    fun h => Set.ext fun p => h _ (app_mem_outside hr X p)

/-- The number `-1/2`, `0` or `1/2`. -/
def gapAt (j : Fin 3) : ℝ :=
  ((j : ℕ) - 1) / 2

/-- The three numbers lie between `-1` and `1`. -/
theorem gapAt_mem (j : Fin 3) : -1 < gapAt j ∧ gapAt j < 1 := by
  fin_cases j <;> norm_num [gapAt]

/-- The three numbers are in increasing order. -/
theorem gapAt_strictMono : StrictMono gapAt := fun i j h => by
  have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  simp only [gapAt]
  linarith

/-- The number `-1/4` or `1/4`. -/
def pointAt (i : Fin 2) : ℝ :=
  (2 * (i : ℕ) - 1) / 4

/-- The two numbers lie between `-1` and `1`. -/
theorem pointAt_mem (i : Fin 2) : pointAt i ∈ Ioo (-1 : ℝ) 1 := by
  fin_cases i <;> norm_num [pointAt]

/-- The `i`-th of the two numbers is less than the `j`-th of the three exactly if `i < j`. -/
theorem pointAt_lt_iff (i : Fin 2) (j : Fin 3) : pointAt i < gapAt j ↔ i.castSucc < j := by
  fin_cases i <;> fin_cases j <;> norm_num [pointAt, gapAt] <;> decide

/-- The two numbers are none of the three. -/
theorem pointAt_ne (i : Fin 2) (j : Fin 3) : pointAt i ≠ gapAt j := by
  fin_cases i <;> fin_cases j <;> norm_num [pointAt, gapAt]

/-- As many of the two numbers lie below a gap as its index says. -/
theorem sum_pointAt (j : Fin 3) :
    ∑ i, {t | t < gapAt j}.indicator (1 : ℝ → ℤ) (pointAt i) = (j : ℕ) := by
  have h (i : Fin 2) : {t | t < gapAt j}.indicator (1 : ℝ → ℤ) (pointAt i) =
      if i.castSucc < j then 1 else 0 := by
    rw [Set.indicator_apply]
    exact if_congr (pointAt_lt_iff i j) rfl rfl
  rw [Finset.sum_congr rfl fun i _ => h i]
  clear h
  decide +revert

variable {p : Fin 2 → c.pt}

variable (f p) in
/-- The configurations of gaps that avoid given points. -/
abbrev Avoiding : Type :=
  {X : FewGaps // ∀ i, f (p i) ∈ X.1.outside}

variable (f p) in
/-- The inclusion in all configurations. -/
abbrev avoidingι : Avoiding f p ⥤ FewGaps :=
  (Subtype.mono_coe fun X : FewGaps => ∀ i, f (p i) ∈ X.1.outside).functor

variable (hp : ∀ i, f (p i) = pointAt i)

/-- Some of the three gaps. -/
def config {n : ℕ} (hn : n ≤ 1) (j : Fin (n + 1) → Fin 3) (hj : StrictMono j) : Avoiding f p :=
  ⟨⟨⟨n, gapAt ∘ j, gapAt ∘ j, fun _ => le_rfl, fun i => (gapAt_mem (j i)).1,
    fun i => (gapAt_mem (j i)).2, gapAt_strictMono.comp hj⟩, hn⟩,
      fun i => hp i ▸ ⟨Set.Ioo_subset_Icc_self (pointAt_mem i),
        fun k => (pointAt_ne i (j k)).lt_or_gt⟩⟩

/-- One gap. -/
def oneGap (a : Fin 3) : Avoiding f p :=
  config hp zero_le_one (fun _ => a) (Subsingleton.strictMono (α := Fin 1) _)

/-- Two gaps. -/
def twoGaps {a b : Fin 3} (h : a < b) : Avoiding f p :=
  config hp le_rfl ![a, b]
    ((Fin.strictMono_iff_lt_succ (n := 1)).2 fun i => by rwa [Subsingleton.elim i 0])

/-- The subset with two gaps lies in the subset with the first one alone. -/
theorem twoGaps_le_left {a b : Fin 3} (h : a < b) : twoGaps hp h ≤ oneGap hp a :=
  fun _ => ⟨(0 : Fin 2), le_refl (gapAt a), le_refl (gapAt a)⟩

/-- The subset with two gaps lies in the subset with the second one alone. -/
theorem twoGaps_le_right {a b : Fin 3} (h : a < b) : twoGaps hp h ≤ oneGap hp b :=
  fun _ => ⟨(1 : Fin 2), le_refl (gapAt b), le_refl (gapAt b)⟩

/-- The loop of the six configurations: the weights are not differences. -/
theorem not_forall_jump (g : Avoiding f p → ℤˣ) (n : Avoiding f p → ℤ)
    (h₁ : ∀ a, n (oneGap hp a) = (a : ℕ))
    (h₂ : ∀ (a b : Fin 3) (h : a < b), n (twoGaps hp h) = (a : ℕ)) :
    ¬ ∀ ⦃k l⦄, k ≤ l → g l * jump (n k) (n l) = g k := fun hg => by
  have key {a b : Fin 3} (h : a < b) : g (oneGap hp b) * jump (a : ℕ) (b : ℕ) =
      g (oneGap hp a) := by
    have e₀ := hg (twoGaps_le_left hp h)
    have e₁ := hg (twoGaps_le_right hp h)
    rw [h₂, h₁] at e₀ e₁
    rw [jump_self, mul_one] at e₀
    exact e₁.trans e₀.symm
  have e₀ : g (oneGap hp 1) * -1 = g (oneGap hp 0) := key (show (0 : Fin 3) < 1 by decide)
  have e₁ : g (oneGap hp 2) * 1 = g (oneGap hp 1) := key (show (1 : Fin 3) < 2 by decide)
  have e₂ : g (oneGap hp 2) * 1 = g (oneGap hp 0) := key (show (0 : Fin 3) < 2 by decide)
  rw [← e₂, ← e₁] at e₀
  exact absurd (mul_eq_left.1 e₀) (by decide)

include hp in
/-- The weights on the sums of simplices in the pieces are not differences. -/
theorem not_exists_potential (hr : ∀ U, range (c.ι.app U) = f ⁻¹' U.down.1)
    (hc : ∀ U, Function.Injective (c.ι.app U)) :
    ¬ ∃ g : (chainValues (gapDiagram D ⋙ chainsKan)) _⦋0⦌ → ℤˣ,
      ∀ e : (chainValues (gapDiagram D ⋙ chainsKan)) _⦋1⦌, g ((chainValues _).δ 0 e) *
        EdgeWeights.weight ((weights (isClopen_below hr) (isOneStep_below hr)).app _ e) =
          g ((chainValues _).δ 1 e) := fun hg => by
  have hq (k : Avoiding f p) (i : Fin 2) : ∃ q : (gapDiagram D).obj k.1, c.ι.app _ q = p i :=
    (Set.ext_iff.1 (hr _) _).2 (k.2 i)
  choose q hq using hq
  obtain ⟨g, hg⟩ := exists_potential_points (I := avoidingι f p) (z := fun k => pointSum (q k))
    (isClopen_below hr) (isOneStep_below hr) (fun k l a => (map_pointSum _ _).trans
      (congrArg pointSum (funext fun i => hc _ ((ConcreteCategory.congr_hom
        (c.w (fewGaps.ι.map (toSubset.map ((avoidingι f p).map a)))) _).trans
          ((hq k i).trans (hq l i).symm))))) hg
  have hn {n : ℕ} (hn : n ≤ 1) (j : Fin (n + 1) → Fin 3) (hj : StrictMono j) :
      count (below c f (config hp hn j hj).1) (pointSum (q (config hp hn j hj))) = (j 0 : ℕ) := by
    refine (count_pointSum _ _).trans (Eq.trans ?_ (sum_pointAt (j 0)))
    exact Finset.sum_congr rfl fun i _ => congrArg ({t | t < gapAt (j 0)}.indicator (1 : ℝ → ℤ))
      ((congrArg f (hq _ i)).trans (hp i))
  exact not_forall_jump hp g (fun k => count (below c f k.1) (pointSum (q k))) (fun _ => hn _ _ _)
    (fun _ _ _ => hn _ _ _) fun k l h => hg (homOfLE h)

end Pieces

/-- The chains of a point have degenerate edges only. -/
theorem eq_σ_chains_point (s : (chainsKan.obj (TopCat.of PUnit)).obj _⦋1⦌) :
    s = (chainsKan.obj (TopCat.of PUnit)).obj.σ 0
      ((chainsKan.obj (TopCat.of PUnit)).obj.δ 0 s) := by
  let K := TopCat.toSSet.obj (TopCat.of PUnit.{1})
  have : Subsingleton (K _⦋1⦌) := (TopCat.toSSetObjEquiv (TopCat.of PUnit) _).subsingleton
  refine Eq.symm ((Finsupp.mapDomain_comp (f := K.δ 0) (g := K.σ 0) (v := s)).symm.trans ?_)
  exact (congrArg (fun g => Finsupp.mapDomain g s) (Subsingleton.elim (K.σ 0 ∘ K.δ 0) id)).trans
    Finsupp.mapDomain_id

/-- The infinity-category of chains on a space, not as a family with one member. -/
def chainsInCat : nerve TopCat.{0} ⟶ SimplicialNerve CatObj.{0} :=
  (nerveMap chainsKan ≫ ofNerve Kan.{0}) ≫ mapOfEnriched SpacesInCat.kanToCat

/-- Chains as families with one member, with the family forgotten, are the chains. -/
theorem chainsCat_comp_singleCat_inv :
    FormalSums.chainsCat ≫ FormalSums.singleCat.inv = chainsInCat := by
  simp only [FormalSums.chainsCat, chainsInCat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The chains of a contractible space are those of a point. -/
theorem exists_isInvertibleEdge_point (Y : TopCat.{0}) [ContractibleSpace Y] :
    ∃ e : Edge (chainsInCat.app (op ⦋0⦌) (nerveEquiv.symm Y))
      ((mapOfEnriched SpacesInCat.kanToCat).app _ (vertexOf (chainsKan.obj (TopCat.of PUnit)))),
      IsInvertibleEdge e := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  let g : Y ⟶ TopCat.of PUnit := TopCat.ofHom (.const _ PUnit.unit)
  have hg := (chainsKan.isInvertibleEdge g ⟨.const _ y, hy.symm, .refl _⟩).map
    (mapOfEnriched SpacesInCat.kanToCat)
  have s₁ := (SSet.δ_naturality_apply chainsInCat 1 (ComposableArrows.mk₁ g)).symm.trans
    (congrArg (chainsInCat.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      (nerve TopCat).δ 1 (ComposableArrows.mk₁ g) = nerveEquiv.symm Y))
  have s₀ := (SSet.δ_naturality_apply chainsInCat 0 (ComposableArrows.mk₁ g)).symm.trans
    (congrArg (chainsInCat.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      (nerve TopCat).δ 0 (ComposableArrows.mk₁ g) = nerveEquiv.symm (TopCat.of PUnit)))
  have s₂ := congrArg (fun y => (mapOfEnriched SpacesInCat.kanToCat).app (op ⦋0⦌)
    ((ofNerve Kan.{0}).app (op ⦋0⦌) y)) (ComposableArrows.ext₀ rfl :
      (nerveMap chainsKan).app (op ⦋0⦌) (nerveEquiv.symm (TopCat.of PUnit)) =
        nerveEquiv.symm (chainsKan.obj (TopCat.of PUnit)))
  exact ⟨Edge.mk _ s₁ (s₀.trans s₂), isInvertibleEdge_of_edge_eq (f := Edge.map _ _) rfl hg⟩

/-- **The chains of a contractible space that is cut in two are not the colimit of those of the
pieces over subsets with at most two gaps**: the bar construction may not be cut off at simplicial
degree one. -/
theorem not_isColimitCocone {D : Disc.{0} (Icc (-1 : ℝ) 1) ⥤ TopCat.{0}} (c : Cocone D)
    [ContractibleSpace c.pt] (f : C(c.pt, ℝ)) (hf : Ioo (-1) 1 ⊆ range f)
    (hr : ∀ U, range (c.ι.app U) = f ⁻¹' U.down.1) (hc : ∀ U, Function.Injective (c.ι.app U))
    (y : (underlying CatInftyTimes.proj.{0} : SSet.{1}) _⦋0⦌) :
    ¬ IsColimitCocone (nerveCocone (c.whisker fewGaps.ι) ≫ FormalSums.chainsCat) y := fun hh => by
  choose p hp using fun i => hf (pointAt_mem i)
  refine not_exists_potential hp hr hc ?_
  replace hh := hh.comp_iso FormalSums.singleCat.symm
  rw [Iso.symm_hom, Category.assoc, chainsCat_comp_singleCat_inv] at hh
  have h₀ : ι₀ ≫ nerveCocone (c.whisker fewGaps.ι) ≫ chainsInCat =
      nerveMap (ofSubset ⋙ gapDiagram D ⋙ chainsKan) ≫ ofNerve Kan.{0} ≫
        mapOfEnriched SpacesInCat.kanToCat := by
    rw [← Category.assoc, ι₀_nerveCocone]
    have e : ofSubset ⋙ gapDiagram D ⋙ chainsKan = (fewGaps.ι ⋙ D) ⋙ chainsKan :=
      congrArg (· ⋙ fewGaps.ι ⋙ D ⋙ chainsKan) ofSubset_toSubset
    rw [e]
    rfl
  have h₁ : chainsInCat.app (op ⦋0⦌) (nerveEquiv.symm c.pt) =
      FormalSums.singleCat.inv.app _ y := by
    let v : (nerve fewGaps.FullSubcategory) _⦋0⦌ := nerveEquiv.symm (toSubset.obj
      ⟨⟨0, 0, 0, fun _ => le_rfl, fun _ => by norm_num, fun _ => by norm_num, fun i j h => by lia⟩,
        zero_le_one⟩)
    have h : SSet.const (X := nerve fewGaps.FullSubcategory)
        (chainsInCat.app _ (nerveEquiv.symm c.pt)) =
          SSet.const (FormalSums.singleCat.inv.app _ y) :=
      (const_comp _ chainsInCat).symm.trans ((congrArg (· ≫ chainsInCat)
        (ι₁_nerveCocone (c.whisker fewGaps.ι)).symm).trans ((Category.assoc _ _ _).trans hh.1))
    have h' := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) v
    rwa [SSet.const_app_vertex, SSet.const_app_vertex] at h'
  rw [← h₁] at hh
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_point c.pt
  exact EdgeWeights.exists_potential_of_isColimitCocone ofSubset hh h₀ eq_σ_chains_point he _

end FurtherNotions.TruncatedBar

end
