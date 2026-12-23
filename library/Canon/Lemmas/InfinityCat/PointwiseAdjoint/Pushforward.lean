import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence

/-!
# Pushforward of a left fibration along a map to a quasicategory

Let `z : Z ⟶ K` be a map to a quasicategory and `p : W ⟶ Z` a map.  The pushforward of `p` along
`z` is the part of the mapping object of `z` and `p ≫ z` that lies over the identity of `Z`: maps
to it over `K` from `T` are maps `g` to `W` from the triples of a point of `T`, an arrow out of
its image and a point of `Z` over the end of the arrow, with `g ≫ p` the end of the triple.  So
its fibre over a vertex `y` is the space of sections of `p` over the comma `y ↓ z`, the pointwise
formula for the right Kan extension.  It is a left fibration when `p` is one.

## Main definitions and results

* `InfinityCat.endsPushforward z p`, with `adjunctMap`, `lift` and `hom_ext`: maps into it.
* `InfinityCat.endsPushforward.leftFibrations_hom`: it is a left fibration.
* `InfinityCat.endsPushforward.curriedMap`: spaces of maps into it are spaces of maps out of the
  triples, an isomorphism natural in the target.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace mappingFibration

variable {S : SSet.{u}} {N W W' T : Over S}

/-- The correspondence is natural in the target, read on maps out of triples. -/
theorem ofAdjunct_postcomp (g : (arrowsOut N).obj T ⟶ W) (g' : W ⟶ W') :
    ofAdjunct g ≫ postcomp N g' = ofAdjunct (g ≫ g') :=
  Over.OverMorphism.ext (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    congrArg (MappingSimplex.mk _) (Category.assoc _ _ _))

/-- The correspondence is natural in the target. -/
theorem adjunct_postcomp (f : T ⟶ mappingFibration N W) (g' : W ⟶ W') :
    adjunct (f ≫ postcomp N g') = adjunct f ≫ g' := by
  refine (homEquiv (N := N) (W := W')).symm.injective ((ofAdjunct_adjunct _).trans ?_)
  exact (congrArg (· ≫ postcomp N g') (ofAdjunct_adjunct f).symm).trans
    (ofAdjunct_postcomp (adjunct f) g')

end mappingFibration

namespace endsPushforward

variable {K Z W : SSet.{u}} (z : Z ⟶ K) (p : W ⟶ Z)

/-- The source of the pushforward, as an object over `K`. -/
abbrev target : Over K := Over.mk (p ≫ z)

/-- The map to `Z`, over `K`. -/
abbrev targetHom : target z p ⟶ Over.mk z := Over.homMk p rfl

/-- The ends of triples, as a map over `K`. -/
abbrev endHom (T : Over K) : (arrowsOut (Over.mk z)).obj T ⟶ Over.mk z :=
  Over.homMk (tripleEnd T.hom z) rfl

/-- The section of the mapping object of `z` with itself given by the identity of `Z`. -/
def identitySection : Over.mk (𝟙 K) ⟶ mappingFibration (Over.mk z) (Over.mk z) :=
  mappingFibration.ofAdjunct (endHom z _)

/-- The identity section pulled back to an object over `K` is given by the ends. -/
theorem adjunct_toIdentitySection (T : Over K) :
    mappingFibration.adjunct
        (Over.homMk (U := T) (V := Over.mk (𝟙 K)) T.hom (Category.comp_id _) ≫ identitySection z) =
      endHom z T := by
  rw [mappingFibration.adjunct_comp, identitySection, mappingFibration.adjunct_ofAdjunct]
  refine Over.OverMorphism.ext ((congrArg (· ≫ _)
    (mappingFibration.arrowsOut_map_left_eq _ _)).trans ?_)
  exact arrowTriplesMap_end _ _ _

end endsPushforward

open endsPushforward in
/-- The pushforward of `p : W ⟶ Z` along `z : Z ⟶ K`: the part of the mapping object over the
identity of `Z`. -/
def endsPushforward {K Z W : SSet.{u}} (z : Z ⟶ K) (p : W ⟶ Z) : Over K :=
  Over.mk (pullback.snd (mappingFibration.postcomp (Over.mk z) (targetHom z p)).left
    (identitySection z).left)

namespace endsPushforward

variable {K Z W : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z} {T T' : Over K}

variable (z p) in
/-- The inclusion into the mapping object. -/
def toMapping : endsPushforward z p ⟶ mappingFibration (Over.mk z) (target z p) :=
  Over.homMk (pullback.fst _ _) (by
    refine (congrArg (pullback.fst _ _ ≫ ·)
      (Over.w (mappingFibration.postcomp (Over.mk z) (targetHom z p))).symm).trans ?_
    refine pullback.condition_assoc _ |>.trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (Over.w (identitySection z))).trans
      (Category.comp_id _))

/-- The map out of the triples of a map to the pushforward. -/
def adjunctMap (f : T ⟶ endsPushforward z p) : arrowTriples T.hom z ⟶ W :=
  (mappingFibration.adjunct (f ≫ toMapping z p)).left

/-- The map out of triples lies over the ends. -/
theorem adjunctMap_comp (f : T ⟶ endsPushforward z p) :
    adjunctMap f ≫ p = tripleEnd T.hom z := by
  have h : (f ≫ toMapping z p) ≫ mappingFibration.postcomp (Over.mk z) (targetHom z p) =
      Over.homMk (U := T) (V := Over.mk (𝟙 K)) T.hom (Category.comp_id _) ≫ identitySection z :=
    Over.OverMorphism.ext ((Category.assoc _ _ _).trans
      ((congrArg (f.left ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w f)))))
  have h' := congrArg mappingFibration.adjunct h
  rw [mappingFibration.adjunct_postcomp, adjunct_toIdentitySection] at h'
  exact congrArg CommaMorphism.left h'

/-- A map out of the triples over their ends, read as a map over `K`. -/
abbrev overEnds (T : Over K) (g : arrowTriples T.hom z ⟶ W) (hg : g ≫ p = tripleEnd T.hom z) :
    (arrowsOut (Over.mk z)).obj T ⟶ target z p :=
  Over.homMk g ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) hg))

/-- A map out of the triples over their ends lies over the identity section. -/
theorem ofAdjunct_overEnds (T : Over K) (g : arrowTriples T.hom z ⟶ W)
    (hg : g ≫ p = tripleEnd T.hom z) :
    mappingFibration.ofAdjunct (overEnds T g hg) ≫
        mappingFibration.postcomp (Over.mk z) (targetHom z p) =
      Over.homMk (U := T) (V := Over.mk (𝟙 K)) T.hom (Category.comp_id _) ≫ identitySection z := by
  refine mappingFibration.homEquiv.injective ?_
  change mappingFibration.adjunct _ = mappingFibration.adjunct _
  rw [mappingFibration.adjunct_postcomp, mappingFibration.adjunct_ofAdjunct,
    adjunct_toIdentitySection]
  exact Over.OverMorphism.ext hg

/-- A map out of the triples over their ends gives a map to the pushforward. -/
def lift (T : Over K) (g : arrowTriples T.hom z ⟶ W) (hg : g ≫ p = tripleEnd T.hom z) :
    T ⟶ endsPushforward z p :=
  Over.homMk (pullback.lift (mappingFibration.ofAdjunct (overEnds T g hg)).left
    T.hom
    (congrArg CommaMorphism.left (ofAdjunct_overEnds T g hg))) (pullback.lift_snd _ _ _)

/-- The map out of triples of a lift is the given one. -/
@[simp]
theorem adjunctMap_lift (T : Over K) (g : arrowTriples T.hom z ⟶ W)
    (hg : g ≫ p = tripleEnd T.hom z) : adjunctMap (lift T g hg) = g := by
  let g' := overEnds T g hg
  have h : lift T g hg ≫ toMapping z p = mappingFibration.ofAdjunct g' :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  exact congrArg CommaMorphism.left
    ((congrArg mappingFibration.adjunct h).trans (mappingFibration.adjunct_ofAdjunct g'))

/-- Maps to the pushforward are determined by their maps out of triples. -/
theorem hom_ext {f f' : T ⟶ endsPushforward z p} (h : adjunctMap f = adjunctMap f') : f = f' := by
  have h' : f ≫ toMapping z p = f' ≫ toMapping z p :=
    mappingFibration.homEquiv.injective (Over.OverMorphism.ext h)
  exact Over.OverMorphism.ext (pullback.hom_ext (congrArg CommaMorphism.left h')
    ((Over.w f).trans (Over.w f').symm))

/-- The map out of triples is natural in the source. -/
theorem adjunctMap_naturality (k : T' ⟶ T) (f : T ⟶ endsPushforward z p) :
    adjunctMap (k ≫ f) = arrowTriplesMap k.left (Over.w k) z ≫ adjunctMap f := by
  unfold adjunctMap
  rw [Category.assoc, mappingFibration.adjunct_comp]
  exact congrArg (· ≫ _) (mappingFibration.arrowsOut_map_left_eq _ k)

/-- **The pushforward of a left fibration is a left fibration.** -/
theorem leftFibrations_hom [SSet.Quasicategory K] (hp : SSet.leftFibrations p) :
    SSet.leftFibrations (endsPushforward z p).hom := by
  rintro _ _ _ ⟨k, hk⟩
  refine ⟨fun {f σ} sq ↦ ?_⟩
  rename_i n
  let C := (SSet.horn.{u} (n + 1) k).ι
  let f' : Over.mk (C ≫ σ) ⟶ endsPushforward z p := Over.homMk f sq.w
  obtain ⟨w, hw, hwf⟩ := exists_extension_over_ends_of_horn hp k hk σ z (adjunctMap f')
    (adjunctMap_comp f')
  let c : Over.mk (C ≫ σ) ⟶ Over.mk σ := Over.homMk C rfl
  let g := lift (Over.mk σ) w hw
  have hg : c ≫ g = f' := by
    refine hom_ext ?_
    rw [adjunctMap_naturality, adjunctMap_lift]
    exact hwf
  have h₁ : C ≫ g.left = f := by
    have h := congrArg CommaMorphism.left hg
    exact h
  exact ⟨⟨⟨g.left, h₁, Over.w g⟩⟩⟩

/-- A simplex of the space of maps to the pushforward, as a map out of a cylinder. -/
abbrev cylinderHom {n : SimplexCategoryᵒᵖ}
    (h : (mapOver T.hom (endsPushforward z p).hom).obj n) :
    mappingFibration.cylinderOver T (SSet.stdSimplex.obj n.unop) ⟶ endsPushforward z p :=
  Over.homMk h.1 h.2

variable (z p) in
/-- Spaces of maps to the pushforward as spaces of maps out of triples. -/
def curriedMap (T : Over K) :
    mapOver T.hom (endsPushforward z p).hom ⟶ mapOver (tripleEnd T.hom z) p where
  app n := ↾fun h ↦ ⟨mappingFibration.cylinderTriple T.hom z _ ≫ adjunctMap (cylinderHom h), by
    rw [Category.assoc, adjunctMap_comp]
    exact mappingFibration.cylinderTriple_end T.hom z _⟩
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
    let a := SSet.stdSimplex.map θ.unop
    let k : mappingFibration.cylinderOver T (SSet.stdSimplex.obj m.unop) ⟶
        mappingFibration.cylinderOver T (SSet.stdSimplex.obj n.unop) :=
      Over.homMk (T.left ◁ a) (whiskerLeft_fst_assoc _ _ _)
    have e : cylinderHom ((mapOver T.hom (endsPushforward z p).hom).map θ h) = k ≫ cylinderHom h :=
      Over.OverMorphism.ext rfl
    change _ = (arrowTriples T.hom z ◁ a) ≫ mappingFibration.cylinderTriple T.hom z _ ≫ _
    rw [← Category.assoc, ← mappingFibration.cylinderTriple_natural, Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg adjunctMap e).trans (adjunctMap_naturality k (cylinderHom h)))

instance (T : Over K) : IsIso (curriedMap z p T) := by
  suffices ∀ n, Function.Bijective ((curriedMap z p T).app n) from by
    have : ∀ n, IsIso ((curriedMap z p T).app n) := fun n ↦ (isIso_iff_bijective _).2 (this n)
    exact NatIso.isIso_of_isIso_app _
  intro n
  refine ⟨fun a b h ↦ ?_, fun g ↦ ?_⟩
  · exact Subtype.ext (congrArg CommaMorphism.left (hom_ext (f := cylinderHom a)
      (f' := cylinderHom b)
      ((cancel_epi (mappingFibration.cylinderTriple T.hom z _)).1 (congrArg Subtype.val h))))
  · let C := mappingFibration.cylinderOver T (SSet.stdSimplex.obj n.unop)
    let w : arrowTriples C.hom z ⟶ W := inv (mappingFibration.cylinderTriple T.hom z _) ≫ g.1
    have hw : w ≫ p = tripleEnd C.hom z := by
      rw [Category.assoc, g.2, IsIso.inv_comp_eq]
      exact (mappingFibration.cylinderTriple_end T.hom z _).symm
    refine ⟨⟨(lift C w hw).left, Over.w (lift C w hw)⟩, Subtype.ext ?_⟩
    change mappingFibration.cylinderTriple T.hom z _ ≫ adjunctMap (lift C w hw) = g.1
    rw [adjunctMap_lift]
    exact IsIso.hom_inv_id_assoc _ _

end endsPushforward

end InfinityCat
