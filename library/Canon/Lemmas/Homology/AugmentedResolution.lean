/-
The resolution of an object by the powers of an augmented endofunctor.
-/
import Canon.Lemmas.Homology.ContractibleRange
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.Additive

/-!
# Augmented resolutions

Let `G` be an additive endofunctor of a preadditive category with a natural transformation
`ε : G ⟶ 𝟭`, and `I` an object.  The complex `⋯ → G (G I) → G I → I` with `I` in degree `0` and
the differentials defined by `d₁ = ε` and `dₖ₊₁ = ε - G dₖ` is `AugmentedResolution.cochain`.  If
an additive functor `U` sends `ε` to a split epimorphism, naturally, it sends the resolution to a
contractible complex (`AugmentedResolution.isContractibleOn_cochain`).  The dual statement for a
coaugmentation `η : 𝟭 ⟶ G` concerns the chain complex `I → G I → G (G I) → ⋯` in degrees
`0, -1, -2, …` (`AugmentedResolution.chain`).

These are the bar complexes that give categorified Jones–Wenzl projectors.
-/

open CategoryTheory Limits HomologicalComplex

namespace AugmentedResolution

universe v u v' u'

variable {V : Type u} [Category.{v} V] [Preadditive V] (G : V ⥤ V) [G.Additive] (I Z : V)

/-- The powers `I`, `G I`, `G (G I)`, … -/
def power : ℕ → V
  | 0 => I
  | k + 1 => G.obj (power k)

/-- The objects of the resolution in all degrees: `G ^ k I` in degree `-k` and `Z` above. -/
def degreeObj : ℤ → V
  | Int.negSucc k => power G I (k + 1)
  | Int.ofNat 0 => I
  | Int.ofNat (_ + 1) => Z

variable {G}

/-- The augmentation at an object. -/
def aug (ε : G ⟶ 𝟭 V) (X : V) : G.obj X ⟶ X := ε.app X

/-- The coaugmentation at an object. -/
def coaug (η : 𝟭 V ⟶ G) (X : V) : X ⟶ G.obj X := η.app X

omit [Preadditive V] [G.Additive] in
/-- The augmentation is natural. -/
theorem map_comp_aug (ε : G ⟶ 𝟭 V) {X Y : V} (f : X ⟶ Y) :
    G.map f ≫ aug ε Y = aug ε X ≫ f :=
  ε.naturality f

omit [Preadditive V] [G.Additive] in
/-- The coaugmentation is natural. -/
theorem comp_coaug (η : 𝟭 V ⟶ G) {X Y : V} (f : X ⟶ Y) :
    f ≫ coaug η Y = coaug η X ≫ G.map f :=
  η.naturality f

/-- One step of the recursion: from `d : G Y ⟶ Y` the map `ε - G d`. -/
def step (ε : G ⟶ 𝟭 V) {Y : V} (d : G.obj Y ⟶ Y) : G.obj (G.obj Y) ⟶ G.obj Y :=
  aug ε (G.obj Y) - G.map d

/-- One step of the dual recursion: from `d : Y ⟶ G Y` the map `η - G d`. -/
def costep (η : 𝟭 V ⟶ G) {Y : V} (d : Y ⟶ G.obj Y) : G.obj Y ⟶ G.obj (G.obj Y) :=
  coaug η (G.obj Y) - G.map d

/-- The differentials from `G ^ (k + 1) I` to `G ^ k I`. -/
def diff (ε : G ⟶ 𝟭 V) : ∀ k, power G I (k + 1) ⟶ power G I k
  | 0 => aug ε I
  | k + 1 => step ε (diff ε k)

/-- The differentials from `G ^ k I` to `G ^ (k + 1) I`. -/
def codiff (η : 𝟭 V ⟶ G) : ∀ k, power G I k ⟶ power G I (k + 1)
  | 0 => coaug η I
  | k + 1 => costep η (codiff η k)

omit [G.Additive] in
/-- The step of the augmentation itself composes with it to zero. -/
theorem step_aug_comp (ε : G ⟶ 𝟭 V) (Y : V) : step ε (aug ε Y) ≫ aug ε Y = 0 := by
  rw [step, Preadditive.sub_comp, map_comp_aug, sub_self]

omit [G.Additive] in
/-- The step of the coaugmentation itself composes with it to zero. -/
theorem coaug_comp_costep (η : 𝟭 V ⟶ G) (Y : V) : coaug η Y ≫ costep η (coaug η Y) = 0 := by
  rw [costep, Preadditive.comp_sub, comp_coaug, sub_self]

/-- Two steps of the recursion compose to zero if the step before does. -/
theorem step_comp_step (ε : G ⟶ 𝟭 V) {Y : V} {d : G.obj Y ⟶ Y} (h : step ε d ≫ d = 0) :
    step ε (step ε d) ≫ step ε d = 0 := by
  have e : G.map d = aug ε (G.obj Y) - step ε d := (sub_sub_cancel _ (G.map d)).symm
  have h0 : G.map (step ε d) ≫ G.map d = 0 := by rw [← G.map_comp, h, G.map_zero]
  rw [e, Preadditive.comp_sub] at h0
  conv_lhs => arg 1; rw [step]
  rw [Preadditive.sub_comp, ← map_comp_aug]
  exact h0

/-- Two steps of the dual recursion compose to zero if the step before does. -/
theorem costep_comp_costep (η : 𝟭 V ⟶ G) {Y : V} {d : Y ⟶ G.obj Y} (h : d ≫ costep η d = 0) :
    costep η d ≫ costep η (costep η d) = 0 := by
  have e : G.map d = coaug η (G.obj Y) - costep η d := (sub_sub_cancel _ (G.map d)).symm
  have h0 : G.map d ≫ G.map (costep η d) = 0 := by rw [← G.map_comp, h, G.map_zero]
  rw [e, Preadditive.sub_comp] at h0
  conv_lhs => arg 2; rw [costep]
  rw [Preadditive.comp_sub, comp_coaug]
  exact h0

/-- Two consecutive differentials compose to zero. -/
theorem diff_comp_diff (ε : G ⟶ 𝟭 V) : ∀ k, diff I ε (k + 1) ≫ diff I ε k = 0
  | 0 => step_aug_comp ε I
  | k + 1 => step_comp_step ε (diff_comp_diff ε k)

/-- Two consecutive codifferentials compose to zero. -/
theorem codiff_comp_codiff (η : 𝟭 V ⟶ G) : ∀ k, codiff I η k ≫ codiff I η (k + 1) = 0
  | 0 => coaug_comp_costep η I
  | k + 1 => costep_comp_costep η (codiff_comp_codiff η k)

/-- The differential of the resolution out of degree `p`. -/
def cochainD (ε : G ⟶ 𝟭 V) : ∀ p, degreeObj G I Z p ⟶ degreeObj G I Z (p + 1)
  | Int.negSucc (k + 1) => diff I ε (k + 1)
  | Int.negSucc 0 => diff I ε 0
  | Int.ofNat _ => 0

/-- The differential of the coresolution into degree `p`. -/
def chainD (η : 𝟭 V ⟶ G) : ∀ p, degreeObj G I Z (p + 1) ⟶ degreeObj G I Z p
  | Int.negSucc (k + 1) => codiff I η (k + 1)
  | Int.negSucc 0 => codiff I η 0
  | Int.ofNat _ => 0

/-- The resolution `⋯ → G (G I) → G I → I`, with `Z` in positive degrees. -/
def cochain (ε : G ⟶ 𝟭 V) : CochainComplex V ℤ :=
  CochainComplex.of (degreeObj G I Z) (cochainD I Z ε) fun p => by
    match p with
    | Int.negSucc (k + 2) => exact diff_comp_diff I ε (k + 1)
    | Int.negSucc 1 => exact diff_comp_diff I ε 0
    | Int.negSucc 0 => exact comp_zero
    | Int.ofNat _ => exact zero_comp

/-- The coresolution `I → G I → G (G I) → ⋯` in degrees `0, -1, -2, …`, with `Z` in positive
degrees. -/
def chain (η : 𝟭 V ⟶ G) : ChainComplex V ℤ :=
  ChainComplex.of (degreeObj G I Z) (chainD I Z η) fun p => by
    match p with
    | Int.negSucc (k + 2) => exact codiff_comp_codiff I η (k + 1)
    | Int.negSucc 1 => exact codiff_comp_codiff I η 0
    | Int.negSucc 0 => exact zero_comp
    | Int.ofNat _ => exact zero_comp

section Contraction

variable {W : Type u'} [Category.{v'} W] [Preadditive W]

/-- A contraction of a cochain complex, degree by degree. -/
theorem isContractibleOn_univ_of_up (K : CochainComplex W ℤ) (h : ∀ p, K.X (p + 1) ⟶ K.X p)
    (hh : ∀ p, K.d (p + 1) (p + 1 + 1) ≫ h (p + 1) + h p ≫ K.d p (p + 1) = 𝟙 (K.X (p + 1))) :
    K.IsContractibleOn Set.univ := by
  refine ⟨fun i j => if e : i = j + 1 then (K.XIsoOfEq e).hom ≫ h j else 0, fun i _ => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by ring⟩
  rw [Homotopy.nullHomotopicMap_f (k₂ := p) (k₀ := p + 1 + 1)
    (show (ComplexShape.up ℤ).Rel _ _ from rfl) (show (ComplexShape.up ℤ).Rel _ _ from rfl),
    dif_pos rfl, dif_pos rfl]
  simpa using hh p

/-- A contraction of a chain complex, degree by degree. -/
theorem isContractibleOn_univ_of_down (K : ChainComplex W ℤ) (h : ∀ p, K.X p ⟶ K.X (p + 1))
    (hh : ∀ p, K.d (p + 1) p ≫ h p + h (p + 1) ≫ K.d (p + 1 + 1) (p + 1) = 𝟙 (K.X (p + 1))) :
    K.IsContractibleOn Set.univ := by
  refine ⟨fun i j => if e : j = i + 1 then h i ≫ (K.XIsoOfEq e).inv else 0, fun i _ => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by ring⟩
  rw [Homotopy.nullHomotopicMap_f (k₂ := p + 1 + 1) (k₀ := p)
    (show (ComplexShape.down ℤ).Rel _ _ from rfl) (show (ComplexShape.down ℤ).Rel _ _ from rfl),
    dif_pos rfl, dif_pos rfl]
  simpa using hh p

variable (U : V ⥤ W) [U.Additive]

omit [G.Additive] in
/-- The contraction identity at one step. -/
theorem map_comp_add_step (ε : G ⟶ 𝟭 V) (s : ∀ X, U.obj X ⟶ U.obj (G.obj X))
    (hnat : ∀ {X Y : V} (f : X ⟶ Y), U.map f ≫ s Y = s X ≫ U.map (G.map f))
    (hs : ∀ X, s X ≫ U.map (aug ε X) = 𝟙 (U.obj X)) {Y : V} (d : G.obj Y ⟶ Y) :
    U.map d ≫ s Y + s (G.obj Y) ≫ U.map (step ε d) = 𝟙 (U.obj (G.obj Y)) := by
  rw [step, U.map_sub, Preadditive.comp_sub, hs, hnat, add_sub_cancel]

omit [G.Additive] in
/-- The dual contraction identity at one step. -/
theorem costep_comp_add_map (η : 𝟭 V ⟶ G) (t : ∀ X, U.obj (G.obj X) ⟶ U.obj X)
    (hnat : ∀ {X Y : V} (f : X ⟶ Y), U.map (G.map f) ≫ t Y = t X ≫ U.map f)
    (ht : ∀ X, U.map (coaug η X) ≫ t X = 𝟙 (U.obj X)) {Y : V} (d : Y ⟶ G.obj Y) :
    U.map (costep η d) ≫ t (G.obj Y) + t Y ≫ U.map d = 𝟙 (U.obj (G.obj Y)) := by
  rw [costep, U.map_sub, Preadditive.sub_comp, ht, hnat, sub_add_cancel]

/-- If `U` sends the augmentation naturally to a split epimorphism, the resolution becomes
contractible. -/
theorem isContractibleOn_cochain (hZ : IsZero Z) (ε : G ⟶ 𝟭 V) (s : ∀ X, U.obj X ⟶ U.obj (G.obj X))
    (hnat : ∀ {X Y : V} (f : X ⟶ Y), U.map f ≫ s Y = s X ≫ U.map (G.map f))
    (hs : ∀ X, s X ≫ U.map (ε.app X) = 𝟙 (U.obj X)) :
    ((U.mapHomologicalComplex _).obj (cochain I Z ε)).IsContractibleOn Set.univ := by
  have hs' : ∀ X, s X ≫ U.map (aug ε X) = 𝟙 (U.obj X) := hs
  let h : ∀ p : ℤ, U.obj (degreeObj G I Z (p + 1)) ⟶ U.obj (degreeObj G I Z p) := fun p =>
    match p with
    | Int.negSucc (k + 1) => s (power G I (k + 1))
    | Int.negSucc 0 => s I
    | Int.ofNat _ => 0
  refine isContractibleOn_univ_of_up _ h fun p => ?_
  simp only [Functor.mapHomologicalComplex_obj_d, cochain, CochainComplex.of_d]
  match p with
  | Int.ofNat _ => exact (U.map_isZero hZ).eq_of_src _ _
  | Int.negSucc 0 =>
    exact (congrArg (· + _) comp_zero).trans ((zero_add _).trans (hs' I))
  | Int.negSucc 1 => exact map_comp_add_step U ε s hnat hs' (aug ε I)
  | Int.negSucc (k + 2) => exact map_comp_add_step U ε s hnat hs' (diff I ε (k + 1))

/-- If `U` sends the coaugmentation naturally to a split monomorphism, the coresolution becomes
contractible. -/
theorem isContractibleOn_chain (hZ : IsZero Z) (η : 𝟭 V ⟶ G) (t : ∀ X, U.obj (G.obj X) ⟶ U.obj X)
    (hnat : ∀ {X Y : V} (f : X ⟶ Y), U.map (G.map f) ≫ t Y = t X ≫ U.map f)
    (ht : ∀ X, U.map (η.app X) ≫ t X = 𝟙 (U.obj X)) :
    ((U.mapHomologicalComplex _).obj (chain I Z η)).IsContractibleOn Set.univ := by
  have ht' : ∀ X, U.map (coaug η X) ≫ t X = 𝟙 (U.obj X) := ht
  let h : ∀ p : ℤ, U.obj (degreeObj G I Z p) ⟶ U.obj (degreeObj G I Z (p + 1)) := fun p =>
    match p with
    | Int.negSucc (k + 1) => t (power G I (k + 1))
    | Int.negSucc 0 => t I
    | Int.ofNat _ => 0
  refine isContractibleOn_univ_of_down _ h fun p => ?_
  simp only [Functor.mapHomologicalComplex_obj_d, chain, ChainComplex.of_d]
  match p with
  | Int.ofNat _ => exact (U.map_isZero hZ).eq_of_src _ _
  | Int.negSucc 0 =>
    exact (congrArg (_ + ·) zero_comp).trans ((add_zero _).trans (ht' I))
  | Int.negSucc 1 => exact costep_comp_add_map U η t hnat ht' (coaug η I)
  | Int.negSucc (k + 2) => exact costep_comp_add_map U η t hnat ht' (codiff I η (k + 1))

end Contraction

end AugmentedResolution
