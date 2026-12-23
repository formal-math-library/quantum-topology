import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The action and composition of graphs on the loci of loops

The action of graphs takes the locus of loop graphs and the closure of the points of bounded
loops into the closure of the points of bounded loops, and composition takes two loci of loop
graphs into one. Both follow on closed points from the values on loops, one variable at a time.

## Main results

* `LanglandsSatake.image_prod_subset`: maps out of products and closures of families of points.
* `LanglandsSatake.graphLattice_mem_closure`: the projection.
* `LanglandsSatake.graphAct_mem_closure`: the action.
* `LanglandsSatake.graphComp_mem_loopGraphLocus`, `LanglandsSatake.graphComp_mem_graphLocus`:
  composition.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open LanglandsStatement.MatrixRealisation (subspacePoint)

universe u

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The structure map as a map to the spectrum of the ground field. -/
theorem exists_toPoint (X : Over (Spec (CommRingCat.of k))) :
    ∃ p : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))),
      ∀ z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ X, z ≫ p = 𝟙 _ := by
  refine ⟨Over.homMk X.hom (by simp), fun z => Over.OverMorphism.ext ?_⟩
  refine (Over.w z).trans ?_
  simp

/-- A closed set is in another as soon as its rational points are. -/
theorem subset_of_forall_point {X : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType X.hom]
    {S T : Set X.left} (hS : IsClosed S) (hT : IsClosed T)
    (h : ∀ z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ X,
      z.left.base (IsLocalRing.closedPoint k) ∈ S →
      z.left.base (IsLocalRing.closedPoint k) ∈ T) : S ⊆ T := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  rw [← JacobsonSpace.closure_inter_closedPoints hS]
  refine closure_minimal ?_ hT
  rintro x ⟨hxS, hx⟩
  obtain ⟨z, hz⟩ : ∃ z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ X,
      z.left.base (IsLocalRing.closedPoint k) = x :=
    ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (by
      refine (pointOfClosedPoint_comp X.hom x hx).trans ?_
      simp),
      pointOfClosedPoint_apply X.hom x hx _⟩
  exact hz ▸ h z (hz.symm ▸ hxS)

/-- **A map out of a product takes the pairs from the closures of two families of rational points
into every closed set containing the images of the pairs from the families.** -/
theorem image_prod_subset {X Y Z : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType (X ⨯ Y).hom] (f : X ⨯ Y ⟶ Z) {α β : Type*}
    (a : α → (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ X))
    (b : β → (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ Y))
    {T : Set Z.left} (hT : IsClosed T)
    (h : ∀ i j, (prod.lift (a i) (b j) ≫ f).left.base (IsLocalRing.closedPoint k) ∈ T)
    {p : (X ⨯ Y).left}
    (hp : (prod.fst : X ⨯ Y ⟶ X).left.base p ∈
      closure (Set.range fun i => (a i).left.base (IsLocalRing.closedPoint k)))
    (hq : (prod.snd : X ⨯ Y ⟶ Y).left.base p ∈
      closure (Set.range fun j => (b j).left.base (IsLocalRing.closedPoint k))) :
    f.left.base p ∈ T := by
  obtain ⟨πX, hπX⟩ := exists_toPoint X
  obtain ⟨πY, hπY⟩ := exists_toPoint Y
  have hfst : ∀ (j : β) (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ X),
      x.left.base (IsLocalRing.closedPoint k) ∈
      closure (Set.range fun i => (a i).left.base (IsLocalRing.closedPoint k)) →
        (prod.lift x (b j) ≫ f).left.base (IsLocalRing.closedPoint k) ∈ T := by
    intro j x hx
    let σ : X ⟶ Z := prod.lift (𝟙 X) (πX ≫ b j) ≫ f
    have hσ : ∀ w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ X,
        w ≫ σ = prod.lift w (b j) ≫ f := fun w => by
      rw [← Category.assoc, prod.comp_lift, Category.comp_id, ← Category.assoc w πX, hπX,
        Category.id_comp]
    have hsub : closure (Set.range fun i => (a i).left.base (IsLocalRing.closedPoint k)) ⊆
        σ.left.base ⁻¹' T := by
      refine closure_minimal ?_ (hT.preimage σ.left.continuous)
      rintro _ ⟨i, rfl⟩
      have := h i j
      rw [← hσ] at this
      exact this
    rw [← hσ]
    exact hsub hx
  have key : ∀ z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ X ⨯ Y,
      (z ≫ prod.fst).left.base (IsLocalRing.closedPoint k) ∈
        closure (Set.range fun i => (a i).left.base (IsLocalRing.closedPoint k)) →
      (z ≫ prod.snd).left.base (IsLocalRing.closedPoint k) ∈
        closure (Set.range fun j => (b j).left.base (IsLocalRing.closedPoint k)) →
      (z ≫ f).left.base (IsLocalRing.closedPoint k) ∈ T := by
    intro z hx hy
    let τ : Y ⟶ Z := prod.lift (πY ≫ z ≫ prod.fst) (𝟙 Y) ≫ f
    have hτ : ∀ w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ Y,
        w ≫ τ = prod.lift (z ≫ prod.fst) w ≫ f := fun w => by
      rw [← Category.assoc, prod.comp_lift, Category.comp_id, ← Category.assoc w πY, hπY,
        Category.id_comp]
    have hsub : closure (Set.range fun j => (b j).left.base (IsLocalRing.closedPoint k)) ⊆
        τ.left.base ⁻¹' T := by
      refine closure_minimal ?_ (hT.preimage τ.left.continuous)
      rintro _ ⟨j, rfl⟩
      have := hfst j _ hx
      rw [← hτ] at this
      exact this
    have hz : (z ≫ prod.snd) ≫ τ = z ≫ f := by
      rw [hτ]
      refine congrArg (· ≫ f) (Limits.prod.hom_ext ?_ ?_)
      · exact prod.lift_fst _ _
      · exact prod.lift_snd _ _
    rw [← hz]
    exact hsub hy
  exact subset_of_forall_point
    (S := (prod.fst : X ⨯ Y ⟶ X).left.base ⁻¹'
        closure (Set.range fun i => (a i).left.base (IsLocalRing.closedPoint k)) ∩
      (prod.snd : X ⨯ Y ⟶ Y).left.base ⁻¹'
        closure (Set.range fun j => (b j).left.base (IsLocalRing.closedPoint k)))
    (T := f.left.base ⁻¹' T)
    ((isClosed_closure.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous).inter
      (isClosed_closure.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous))
    (hT.preimage f.left.continuous) (fun z hz => key z hz.1 hz.2) ⟨hp, hq⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

omit [IsAlgClosed k] in
/-- A product of smooth objects over the ground field is of finite type. -/
theorem locallyOfFiniteType_prod (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [Smooth Y.hom] : LocallyOfFiniteType (X ⨯ Y).hom := by
  have := isMultiplicative_smooth.{u}
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @Smooth.{u}
  have : Smooth (X ⨯ Y).hom :=
    ObjectProperty.prop_limit (MorphismProperty.overObj @Smooth.{u}) (pair X Y) fun i => by
      rcases i with ⟨⟨⟩⟩ <;> assumption
  infer_instance

omit [IsAlgClosed k] in
/-- Levels grow. -/
theorem isBounded_mono {K : Type u} [Field K] [Algebra k K] {e M : ℕ} (h : e ≤ M)
    {g : LoopGroup k H K} (hg : ρ.IsBounded e g) : ρ.IsBounded M g :=
  fun j a b n hn => hg j a b n (by omega)

/-- **The action takes the locus of loop graphs and bounded loops to bounded loops.** -/
theorem graphAct_mem_closure (M N : ℕ) {e : ℕ} (he : e ≤ M)
    {p : (graphAmbient ρ M (M + N) ⨯ ρ.latticeAmbient M k).left}
    (hp : (prod.fst : graphAmbient ρ M (M + N) ⨯ ρ.latticeAmbient M k ⟶ _).left.base p ∈
      loopGraphLocus ρ M N)
    (hq : (prod.snd : _ ⟶ ρ.latticeAmbient M k).left.base p ∈
      closure (ρ.loopClosedPoint M '' {h | ρ.IsBounded e h})) :
    (graphAct ρ M (M + N)).left.base p ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded (N + e) g}) := by
  have := locallyOfFiniteType_prod (graphAmbient ρ M (M + N)) (ρ.latticeAmbient M k)
  refine image_prod_subset (graphAct ρ M (M + N))
    (fun g : {g : LoopGroup k H k // ρ.IsBounded N g} => graphPoint ρ M N g.1 g.2)
    (fun h : {h : LoopGroup k H k // ρ.IsBounded e h} => ρ.loopPoint M h.1)
    isClosed_closure (fun g h => ?_) hp ?_
  · rw [graphPoint_loopPoint_graphAct ρ g.2 (isBounded_mono ρ he h.2)]
    exact subset_closure ⟨_, isBounded_mul ρ g.2 h.2, rfl⟩
  · rw [Set.image_eq_range] at hq
    exact hq

/-- **The projection takes the locus of loop graphs to bounded loops.** -/
theorem graphLattice_mem_closure (M N : ℕ) {p : (graphAmbient ρ M (M + N)).left}
    (hp : p ∈ loopGraphLocus ρ M N) :
    (graphLattice ρ M (M + N)).left.base p ∈
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) := by
  have hsub : loopGraphLocus ρ M N ⊆ (graphLattice ρ M (M + N)).left.base ⁻¹'
      closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) := by
    refine closure_minimal ?_ (isClosed_closure.preimage (graphLattice ρ M (M + N)).left.continuous)
    rintro _ ⟨g, rfl⟩
    exact subset_closure ⟨g.1, g.2, (graphLattice_graphPoint_closedPoint ρ g.2).symm⟩
  exact hsub hp

omit [IsAlgClosed k] in
/-- Maps to a product followed by monomorphisms of the factors determine it. -/
theorem pi_factor_ext {C : Type*} [Category C] {ι : Type*} {F G : ι → C} [HasProduct F]
    (i : ∀ j, F j ⟶ G j) [∀ j, Mono (i j)] {Z : C} {f g : Z ⟶ ∏ᶜ F}
    (h : ∀ j, f ≫ Pi.π F j ≫ i j = g ≫ Pi.π F j ≫ i j) : f = g :=
  Pi.hom_ext _ _ fun j => (cancel_mono (i j)).1
    ((Category.assoc _ _ _).trans ((h j).trans (Category.assoc _ _ _).symm))

omit [IsAlgClosed k] in
/-- Moved to an equal index, a map with a property is the map determined by it. -/
theorem comp_eqToHom_eq_of_pred {C : Type*} [Category C] {ι : Type*} {F : ι → C} {a b : ι} {Z : C}
    (p : ∀ i, (Z ⟶ F i) → Prop) {z : Z ⟶ F b} {w : Z ⟶ F a} (h : b = a) (hz : p b z)
    (hw : ∀ z', p a z' → z' = w) : z ≫ eqToHom (congrArg F h) = w := by
  subst h; simpa using hw z hz

omit [IsAlgClosed k] in
/-- Moved to an equal index, a point of a family of sets is one of the set there. -/
theorem mem_iff_eqToHom_mem {B : Scheme.{u}} {ι : Type*} {F : ι → Over B}
    (S : ∀ i, Set (F i).left) {a b : ι} {T : Set (F a).left} (h : b = a) (hT : S a = T)
    (x : (F b).left) : x ∈ S b ↔ (eqToHom (congrArg F h)).left.base x ∈ T := by
  subst h; subst hT; rfl

omit [IsAlgClosed k] in
/-- A point whose factors are the graphs of a loop is the point of the loop. -/
theorem eq_graphPoint_of_factor {K : Type u} [Field K] [Algebra k K] {M L P : ℕ} (hL : L = M + P)
    {g : LoopGroup k H K} (hg : ρ.IsBounded P g)
    (z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ graphAmbient ρ M L)
    (hz : ∀ j, z ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j M) (ρ.Slots j L) =
      subspacePoint (graphWindow ρ M L g j) (finrank_graphWindow_lt ρ M L g j)) :
    z ≫ eqToHom (congrArg (graphAmbient ρ M) hL) = graphPoint ρ M P g hg := by
  refine comp_eqToHom_eq_of_pred (F := graphAmbient ρ M)
    (fun i z' => ∀ j, z' ≫ Pi.π _ j ≫ graphFactorι k (ρ.Slots j M) (ρ.Slots j i) =
      subspacePoint (graphWindow ρ M i g j) (finrank_graphWindow_lt ρ M i g j)) hL hz ?_
  intro z' hz'
  have : ∀ j, Mono (graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + P))) := fun j =>
    haveI := isOpenImmersion_graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + P))
    Over.mono_of_mono_left _
  exact pi_factor_ext (F := fun j => graphFactor k (ρ.Slots j M) (ρ.Slots j (M + P)))
    (fun j => graphFactorι k (ρ.Slots j M) (ρ.Slots j (M + P))) fun j =>
      (hz' j).trans (graphPoint_factor ρ g hg j).symm

/-- **Composition takes loci of loop graphs to a locus of loop graphs.** -/
theorem graphComp_mem_loopGraphLocus (M N N' : ℕ)
    {p : (graphAmbient ρ (M + N) (M + N + N') ⨯ graphAmbient ρ M (M + N)).left}
    (hp : (prod.fst : _ ⟶ graphAmbient ρ (M + N) (M + N + N')).left.base p ∈
      loopGraphLocus ρ (M + N) N')
    (hq : (prod.snd : graphAmbient ρ (M + N) (M + N + N') ⨯ _ ⟶ _).left.base p ∈
      loopGraphLocus ρ M N) :
    (graphComp ρ M (M + N) (M + N + N') ≫
        eqToHom (congrArg (graphAmbient ρ M) (show M + N + N' = M + (N' + N) by omega))).left.base
      p ∈ loopGraphLocus ρ M (N' + N) := by
  have := locallyOfFiniteType_prod (graphAmbient ρ (M + N) (M + N + N'))
    (graphAmbient ρ M (M + N))
  refine image_prod_subset _
    (fun g : {g : LoopGroup k H k // ρ.IsBounded N' g} => graphPoint ρ (M + N) N' g.1 g.2)
    (fun h : {h : LoopGroup k H k // ρ.IsBounded N h} => graphPoint ρ M N h.1 h.2)
    (isClosed_loopGraphLocus ρ M (N' + N)) (fun g h => ?_) hp hq
  rw [← Category.assoc, eq_graphPoint_of_factor ρ (show M + N + N' = M + (N' + N) by omega)
    (isBounded_mul ρ g.2 h.2) _
    fun j => (Category.assoc _ _ _).trans (graphPoint_graphComp_factor ρ g.2 h.2 j)]
  exact subset_closure ⟨⟨_, isBounded_mul ρ g.2 h.2⟩, rfl⟩

omit [IsAlgClosed k] in
/-- The locus at free levels in the coordinates of a gap. -/
theorem mem_graphLocus_iff {a L N : ℕ} (hL : L = a + N) {x : (graphAmbient ρ a L).left} :
    x ∈ graphLocus ρ a L ↔
      (eqToHom (congrArg (graphAmbient ρ a) hL)).left.base x ∈ loopGraphLocus ρ a N :=
  mem_iff_eqToHom_mem (F := graphAmbient ρ a)
    (fun i => (graphLocus ρ a i : Set (graphAmbient ρ a i).left)) hL (coe_graphLocus ρ a N) x

omit [IsAlgClosed k] in
/-- A property of pairs of levels above `a` holds once it holds at sums. -/
theorem forall_le_of_add {a : ℕ} (P : ℕ → ℕ → Prop) (H : ∀ N N', P (a + N) (a + N + N')) {b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) : P b c := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le hbc
  exact H N N'

omit [IsAlgClosed k] in
/-- Moved to an equal index, a value of a map is in the set there. -/
theorem comp_eqToHom_mem_iff {B : Scheme.{u}} {ι : Type*} {F : ι → Over B}
    (S : ∀ i, Set (F i).left) {a b : ι} {T : Set (F a).left} (h : b = a) (hT : S a = T) {W : Over B}
    (f : W ⟶ F b) (p : W.left) :
    (f ≫ eqToHom (congrArg F h)).left.base p ∈ T ↔ f.left.base p ∈ S b := by
  subst h; subst hT; simp

/-- Composition takes loci of loop graphs to a locus of loop graphs, at sums of gaps. -/
theorem graphComp_mem_graphLocus_add (a N N' : ℕ)
    (p : (graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N)).left)
    (hp : (prod.fst : graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N) ⟶ _).left.base
      p ∈ graphLocus ρ (a + N) (a + N + N'))
    (hq : (prod.snd : graphAmbient ρ (a + N) (a + N + N') ⨯ graphAmbient ρ a (a + N) ⟶ _).left.base
      p ∈ graphLocus ρ a (a + N)) :
    (graphComp ρ a (a + N) (a + N + N')).left.base p ∈ graphLocus ρ a (a + N + N') :=
  (comp_eqToHom_mem_iff (F := graphAmbient ρ a)
    (fun i => (graphLocus ρ a i : Set (graphAmbient ρ a i).left))
    (show a + N + N' = a + (N' + N) by omega) (coe_graphLocus ρ a (N' + N))
    (graphComp ρ a (a + N) (a + N + N')) p).1
    (graphComp_mem_loopGraphLocus ρ a N N'
      ((Set.ext_iff.1 (coe_graphLocus ρ (a + N) N') _).1 hp)
      ((Set.ext_iff.1 (coe_graphLocus ρ a N) _).1 hq))

/-- **Composition takes loci of loop graphs to a locus of loop graphs**, at free levels. -/
theorem graphComp_mem_graphLocus {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {p : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left}
    (hp : (prod.fst : _ ⟶ graphAmbient ρ b c).left.base p ∈ graphLocus ρ b c)
    (hq : (prod.snd : graphAmbient ρ b c ⨯ _ ⟶ _).left.base p ∈ graphLocus ρ a b) :
    (graphComp ρ a b c).left.base p ∈ graphLocus ρ a c :=
  forall_le_of_add (fun b c => ∀ p : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left,
    (prod.fst : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _).left.base p ∈ graphLocus ρ b c →
    (prod.snd : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _).left.base p ∈ graphLocus ρ a b →
    (graphComp ρ a b c).left.base p ∈ graphLocus ρ a c)
    (graphComp_mem_graphLocus_add ρ a) hab hbc p hp hq

end LanglandsSatake

end
