import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Criterion
import Canon.Lemmas.SSet.CoconeApexFixed

/-!
# The pointwise criterion read on pairs

A map `c₀` over `Z` from the pairs of a point of `M` and a point of `Z` over the same point of `K`
to `W` sends maps `T ⟶ M` over `K` to maps `T ×_K Z ⟶ W` over `Z`.  If it does so by weak
equivalences for the arrows out of every vertex `y` of `K`, whose product with `Z` is the comma
`y ↓ z`, it does so for `T = K`.  The reason is that the arrows out of `y` contract to the constant
one, by growing arrows from their sources.

## Main results

* `InfinityCat.pairsPush`: the maps on spaces of maps.
* `InfinityCat.isWeakEquivalence_pairsPush`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction SSet.InitialVertex

noncomputable section

namespace SSet.leftFibrations

variable {X T : SSet.{u}} {q : X ⟶ T}

/-- Restriction of maps over the base into a left fibration along a left anodyne monomorphism is a
weak equivalence. -/
theorem isWeakEquivalence_precomp (hq : leftFibrations q) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : leftAnodyne i) {g : A ⟶ T} {h : B ⟶ T} (hih : i ≫ h = g) :
    HigherCat.IsWeakEquivalence (InfinityCat.mapOver.precomp i hih q) := by
  refine CobordismLow.isWeakEquivalence_of_rlp fun {Z W} j _ ↦ ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι' _ hi) (fst B W ≫ h)
    ((A ◁ bot) ≫ InfinityCat.mapOver.ev g q) ((B ◁ top) ≫ InfinityCat.mapOver.ev h q)
    (by rw [Category.assoc, InfinityCat.mapOver.ev_comp, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc, hih])
    (by rw [Category.assoc, InfinityCat.mapOver.ev_comp, whiskerLeft_fst_assoc,
      whiskerLeft_fst_assoc])
    (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, InfinityCat.mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc])
  refine ⟨⟨⟨InfinityCat.mapOver.curry h q L hL, ?_, ?_⟩⟩⟩
  · apply InfinityCat.mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      InfinityCat.mapOver.whiskerLeft_curry_ev, hLv]
  · apply InfinityCat.mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      InfinityCat.mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
      InfinityCat.mapOver.whiskerLeft_curry_ev, hLu]

end SSet.leftFibrations

namespace SSet.ArrowRetraction

variable {B M T : SSet.{u}}

/-- A family of arrows grown from their sources: at time `τ` the arrow runs from the source of
the given one to its point `τ`. -/
def grow (g : M ⟶ (ihom Δ[1]).obj B) : M ⊗ Δ[1] ⟶ (ihom Δ[1]).obj B :=
  toArrows ((α_ _ _ _).hom ≫ (M ◁ InitialVertex.minMap) ≫ toHomotopy g)

/-- The arrows grow from the constant arrows at their sources. -/
theorem ι₀_grow (g : M ⟶ (ihom Δ[1]).obj B) :
    ι₀ ≫ grow g = (g ≫ source B) ≫ constArrow B := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, grow, toHomotopy_toArrows, toHomotopy_comp_constArrow, comp_source,
    ← Category.assoc, ← Category.assoc, ← Category.assoc (fst M Δ[1])]
  congr 1

/-- The arrows grow to the given ones. -/
theorem ι₁_grow (g : M ⟶ (ihom Δ[1]).obj B) : ι₁ ≫ grow g = g := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, grow, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (toHomotopy g)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁]
  · have : (ι₁ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (const (V 1)) (snd M Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_const_one_comp_minMap, Category.id_comp]

/-- The sources of the growing arrows do not move. -/
theorem grow_source (g : M ⟶ (ihom Δ[1]).obj B) :
    grow g ≫ source B = fst M Δ[1] ≫ g ≫ source B := by
  rw [comp_source, comp_source g, grow, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc,
    ← Category.assoc (fst M Δ[1])]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀]
  · have : (ι₀ : M ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (snd M Δ[1]) (const (V 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_comp_minMap_const_zero, ι₀_snd, comp_const]

/-- The ends of the growing arrows run along the given ones. -/
theorem grow_target (g : M ⟶ (ihom Δ[1]).obj B) : grow g ≫ target B = toHomotopy g := by
  rw [comp_target, grow, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (toHomotopy g)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁]
  · have : (ι₁ : M ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (snd M Δ[1]) (const (V 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_comp_minMap_const_one, Category.id_comp]

/-- Growing is natural in the parameter. -/
theorem grow_comp {M' : SSet.{u}} (k : M' ⟶ M) (g : M ⟶ (ihom Δ[1]).obj B) :
    (k ▷ Δ[1]) ≫ grow g = grow (k ≫ g) := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, grow, grow, toHomotopy_toArrows, toHomotopy_toArrows, toHomotopy_comp]
  simp only [← Category.assoc]
  refine congrArg (· ≫ toHomotopy g) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, whiskerLeft_snd,
      whiskerRight_snd, whiskerLeft_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ InitialVertex.minMap) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Constant arrows grow constantly. -/
theorem grow_constArrow (f : M ⟶ B) :
    grow (f ≫ constArrow B) = (fst M Δ[1] ≫ f) ≫ constArrow B := by
  refine toHomotopy_injective ?_
  rw [grow, toHomotopy_toArrows, toHomotopy_comp_constArrow, toHomotopy_comp_constArrow,
    whiskerLeft_fst_assoc]
  simp

variable (q : T ⟶ B)

/-- The arrows out of the points of `T`, over their targets. -/
abbrev outArrows : Over B := Over.mk (pullback.snd q (source B) ≫ target B)

/-- A point as the constant arrow out of it. -/
def constPair : T ⟶ arrowPairs q :=
  pullback.lift (𝟙 T) (q ≫ constArrow B)
    (by rw [Category.id_comp, Category.assoc, constArrow_source, Category.comp_id])

/-- The constant arrow out of a point ends at it. -/
theorem constPair_hom : constPair q ≫ (outArrows q).hom = q := by
  simp only [constPair, Over.mk_hom, pullback.lift_snd_assoc, Category.assoc, constArrow_target,
    Category.comp_id]

/-- The constant arrows form a subobject. -/
theorem mono_constPair : Mono (constPair q) :=
  mono_of_mono_fac (show constPair q ≫ pullback.fst _ _ = 𝟙 _ from pullback.lift_fst _ _ _)

/-- **Arrows out of points contract to the constant arrows.** -/
theorem leftAnodyne_constPair : SSet.leftAnodyne (constPair q) := by
  have := mono_constPair q
  let g := pullback.snd q (source B)
  let H : arrowPairs q ⊗ Δ[1] ⟶ arrowPairs q :=
    pullback.lift (fst _ _ ≫ pullback.fst _ _) (grow g)
      (by rw [grow_source, Category.assoc, pullback.condition])
  refine SSet.leftAnodyne_of_deformation _ (pullback.fst _ _) H (fst _ _) ?_ ?_ ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [H, constPair, Category.assoc, pullback.lift_fst, ι₀_fst_assoc, Category.comp_id]
    · simp only [H, constPair, Category.assoc, pullback.lift_snd, ι₀_grow, g,
        pullback.condition_assoc]
  · refine pullback.hom_ext ?_ ?_
    · simp only [H, Category.assoc, pullback.lift_fst, ι₁_fst_assoc, Category.id_comp]
    · simp only [H, Category.assoc, pullback.lift_snd, ι₁_grow, g, Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · simp only [H, constPair, Category.assoc, pullback.lift_fst, whiskerRight_fst_assoc,
        Category.comp_id]
    · simp only [H, constPair, g, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc (fst T Δ[1]), ← grow_constArrow q, grow_comp, pullback.lift_snd]

/-- A pair of a point and an arrow out of it, with a point of `Z` over the end, read as a triple
with constant arrow out of the arrow, is connected to the same read as the arrow out of the
constant one. -/
theorem exists_homotopy_arrowTriplesMap_constPair {Z : SSet.{u}} (z : Z ⟶ B) :
    ∃ G : arrowTriples q z ⊗ Δ[1] ⟶ arrowTriples (outArrows q).hom z,
      ι₀ ≫ G = arrowTriplesMap (constPair q) (constPair_hom q) z ∧
      ι₁ ≫ G = constTriple (outArrows q).hom z ∧
      G ≫ tripleEnd (outArrows q).hom z = fst _ _ ≫ tripleEnd q z := by
  let g := tripleArrow q z
  let pt : arrowTriples q z ⊗ Δ[1] ⟶ arrowPairs q :=
    pullback.lift (fst _ _ ≫ triplePoint q z) (grow g)
      (by rw [grow_source, Category.assoc, triplePoint_comp])
  refine ⟨triplesLift _ z pt (shrink g) (fst _ _ ≫ tripleEnd q z)
    (by simp only [pt, Over.mk_hom, pullback.lift_snd_assoc, grow_target, shrink_source])
    (by rw [shrink_target, Category.assoc]; exact congrArg (fst _ _ ≫ ·) (tripleArrow_comp q z)), ?_, ?_, triplesLift_end _ _ _ _ _ _ _⟩
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, arrowTriplesMap_point]
      refine pullback.hom_ext ?_ ?_
      · simp only [pt, constPair, Category.assoc, pullback.lift_fst, ι₀_fst_assoc, Category.comp_id]
      · simp only [pt, constPair, Category.assoc, pullback.lift_snd, ι₀_grow, g,
          pullback.condition_assoc]
    · rw [Category.assoc, triplesLift_arrow, ι₀_shrink, arrowTriplesMap_arrow]
    · rw [Category.assoc, triplesLift_end, ι₀_fst_assoc, arrowTriplesMap_end]
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, InfinityCat.mappingFibration.constTriple_point]
      refine pullback.hom_ext ?_ ?_
      · simp only [pt, Category.assoc, pullback.lift_fst, ι₁_fst_assoc]
        rfl
      · simp only [pt, Category.assoc, pullback.lift_snd, ι₁_grow, g]
        rfl
    · rw [Category.assoc, triplesLift_arrow, ι₁_shrink,
        InfinityCat.mappingFibration.constTriple_arrow]
      simp only [g, Over.mk_hom, Category.assoc]
    · rw [Category.assoc, triplesLift_end, ι₁_fst_assoc,
        InfinityCat.mappingFibration.constTriple_end]
      rfl

end SSet.ArrowRetraction

namespace InfinityCat

open mappingFibration

namespace mappingFibration

variable {B T' T'' Z A A' : SSet.{u}}

/-- The pairs of a cylinder are natural in the parameter. -/
theorem cylinderPair_natural (q : T' ⟶ B) (z : Z ⟶ B) (a : A' ⟶ A) :
    cylinderPair q z A' ≫ pairsMap (T' ◁ a) (whiskerLeft_fst_assoc _ _ _) z =
      (pullback q z ◁ a) ≫ cylinderPair q z A := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pairsMap, pullback.lift_fst, cylinderPair, cylinderPair,
      pullback.lift_fst_assoc, pullback.lift_fst]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [Category.assoc, Category.assoc, pairsMap, pullback.lift_snd, cylinderPair, cylinderPair,
      pullback.lift_snd, pullback.lift_snd, whiskerLeft_fst_assoc]

/-- The triples of a cylinder are natural in the object over the base. -/
theorem cylinderTriple_map (i : T'' ⟶ T') {q' : T'' ⟶ B} {q : T' ⟶ B} (hi : i ≫ q = q')
    (z : Z ⟶ B) :
    cylinderTriple q' z A ≫ arrowTriplesMap (i ▷ A) (by rw [whiskerRight_fst_assoc, hi]) z =
      (arrowTriplesMap i hi z ▷ A) ≫ cylinderTriple q z A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc (cylinderTriple q' z A),
      cylinderTriple_point, Category.assoc, cylinderTriple_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp [arrowTriplesMap_point]
  · rw [Category.assoc, arrowTriplesMap_arrow, cylinderTriple_arrow, Category.assoc,
      cylinderTriple_arrow, whiskerRight_fst_assoc, arrowTriplesMap_arrow]
  · rw [Category.assoc, arrowTriplesMap_end, cylinderTriple_end, Category.assoc,
      cylinderTriple_end, whiskerRight_fst_assoc, arrowTriplesMap_end]

/-- Products with `Z` compose. -/
theorem pairsMap_comp {T : SSet.{u}} (k' : T'' ⟶ T') (k : T' ⟶ T) {q'' : T'' ⟶ B} {q' : T' ⟶ B}
    {q : T ⟶ B} (hk' : k' ≫ q' = q'') (hk : k ≫ q = q') (z : Z ⟶ B) :
    pairsMap k' hk' z ≫ pairsMap k hk z =
      pairsMap (k' ≫ k) (by rw [Category.assoc, hk, hk']) z := by
  refine pullback.hom_ext ?_ ?_
  · simp only [pairsMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [pairsMap, Category.assoc, pullback.lift_snd]

end mappingFibration

variable {K Z W M : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z} {m : M ⟶ K}

/-- Composition of maps to `M` with a map out of the pairs of `M`, on spaces of maps. -/
def pairsPush (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z) (T : Over K) :
    mapOver T.hom m ⟶ mapOver (pullback.snd T.hom z) p where
  app n := ↾fun h ↦ ⟨cylinderPair T.hom z _ ≫ pairsMap h.1 h.2 z ≫ c₀, by
    rw [Category.assoc, Category.assoc, hc₀, pairsMap, pullback.lift_snd, cylinderPair,
      pullback.lift_snd]⟩
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
    let a := SSet.stdSimplex.map θ.unop
    change cylinderPair T.hom z _ ≫ pairsMap ((T.left ◁ a) ≫ h.1)
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h.2).trans (whiskerLeft_fst_assoc _ _ _))) z ≫ c₀ =
      (pullback T.hom z ◁ a) ≫ cylinderPair T.hom z _ ≫ pairsMap h.1 h.2 z ≫ c₀
    rw [← reassoc_of% cylinderPair_natural T.hom z a]
    exact congrArg (cylinderPair T.hom z _ ≫ ·) ((congrArg (· ≫ c₀)
      (pairsMap_comp (T.left ◁ a) h.1 (whiskerLeft_fst_assoc _ _ _) h.2 z).symm).trans
        (Category.assoc _ _ _))

/-- Composition with a map out of triples restricts to composition with its restriction to the
pairs. -/
theorem triplesPush_precomp_constTriple (c : arrowTriples m z ⟶ W) (hc : c ≫ p = tripleEnd m z)
    (T : Over K) :
    triplesPush c hc T ≫
        mapOver.precomp (constTriple T.hom z) (constTriple_end T.hom z) p =
      pairsPush (constTriple m z ≫ c) (by rw [Category.assoc, hc, constTriple_end]) T := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  change (constTriple T.hom z ▷ _) ≫ ((triplesPush c hc T).app n h).1 = _
  rw [triplesPush_app_val, ← Category.assoc, constTriple_cylinderTriple, Category.assoc,
    reassoc_of% constTriple_naturality h.1 h.2 z]
  rfl

/-- Composition with a map out of triples is natural in the source. -/
theorem triplesPush_naturality (c : arrowTriples m z ⟶ W) (hc : c ≫ p = tripleEnd m z)
    {T T' : Over K} (i : T' ⟶ T) :
    mapOver.precomp i.left (Over.w i) m ≫ triplesPush c hc T' =
      triplesPush c hc T ≫
        mapOver.precomp (arrowTriplesMap i.left (Over.w i) z) (arrowTriplesMap_end _ _ _) p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  change _ = (arrowTriplesMap i.left (Over.w i) z ▷ _) ≫ ((triplesPush c hc T).app n h).1
  refine (triplesPush_app_val c hc T' _).trans ?_
  rw [triplesPush_app_val]
  change cylinderTriple T'.hom z _ ≫ arrowTriplesMap ((i.left ▷ _) ≫ h.1) _ z ≫ c = _
  rw [← reassoc_of% cylinderTriple_map i.left (Over.w i) z]
  refine congrArg (cylinderTriple T'.hom z _ ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ c) (arrowTriplesMap_comp _ _ _ h.2 z))).symm

/-- **The pointwise criterion on pairs.**  If composition with `c₀` is a weak equivalence on the
arrows out of every vertex, it is one on `K`, that is on sections. -/
theorem isWeakEquivalence_pairsPush [SSet.Quasicategory K] (hm : SSet.leftFibrations m)
    (hp : SSet.leftFibrations p) (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z)
    (h : ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (pairsPush c₀ hc₀ (outArrows (SSet.const y : Δ[0] ⟶ K)))) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (𝟙 K))) := by
  obtain ⟨c, hc, rfl⟩ := exists_triples_extension hm c₀ hc₀
  rw [← triplesPush_precomp_constTriple c hc]
  refine isWeakEquivalence_sectionsMap hm hp c hc fun y ↦ ?_
  let q : Δ[0] ⟶ K := SSet.const y
  let i : Over.mk q ⟶ outArrows q := Over.homMk (constPair q) (constPair_hom q)
  have := mono_constPair q
  have hi : HigherCat.IsWeakEquivalence (mapOver.precomp i.left (Over.w i) m) :=
    hm.isWeakEquivalence_precomp _ (leftAnodyne_constPair q) _
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_homotopy_arrowTriplesMap_constPair q z
  obtain ⟨H⟩ := exists_homotopy_precomp p
    (f := arrowTriplesMap (constPair q) (constPair_hom q) z)
    (g := constTriple (outArrows q).hom z) (arrowTriplesMap_end _ _ _) (constTriple_end _ _)
    G hG₀ hG₁ hG
  refine hi.of_comp_left ?_
  rw [triplesPush_naturality c hc i]
  refine HigherCat.IsWeakEquivalence.of_homotopyClass_eq
    (f := triplesPush c hc (outArrows q) ≫
      mapOver.precomp (constTriple (outArrows q).hom z) (constTriple_end _ _) p) ?_ ?_
  · rw [triplesPush_precomp_constTriple]
    exact h y
  · exact (congrArg (HigherCat.HomotopyClass.precomp (triplesPush c hc (outArrows q)) _)
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H)).symm

end InfinityCat
