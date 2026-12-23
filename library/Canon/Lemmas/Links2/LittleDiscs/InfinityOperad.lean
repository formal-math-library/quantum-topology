import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.RelativeProduct
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Lemmas.Links2.LittleDiscs.Operad

/-!
# The little discs form an ∞-operad

The map `Published2.LittleDiscs.operad.proj ρ hρ` to the nerve of pointed finite sets is an
∞-operad: inert maps have strictly coCartesian lifts, and `n` discs are the product of `n` copies of
one disc relative to the projection.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat Operad

noncomputable section

namespace Published2.LittleDiscs

/-- The unit disc, as a little disc in itself. -/
def unitDisc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : LittleDisk E :=
  ⟨1, 0, one_pos, by simp, fun _ => rfl⟩

section Discs

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]
  (ρ : G →* (E ≃ₗᵢ[ℝ] E))

theorem compDisc_unitDisc_left (d : LittleDisk E × G) : compDisc ρ (unitDisc E, 1) d = d := by
  simp [compDisc, moveCentre, LittleDisk.comp, unitDisc]

theorem compDisc_unitDisc_right (d : LittleDisk E × G) : compDisc ρ d (unitDisc E, 1) = d := by
  simp [compDisc, moveCentre, LittleDisk.comp, unitDisc]

theorem compDisc_unitDisc_mul (g h : G) :
    compDisc ρ (unitDisc E, g) (unitDisc E, h) = (unitDisc E, g * h) := by
  simp [compDisc, moveCentre, LittleDisk.comp, unitDisc]

theorem compDisc_unitDisc_cancel {g h : G} (hgh : g * h = 1) (d : LittleDisk E × G) :
    compDisc ρ (unitDisc E, g) (compDisc ρ (unitDisc E, h) d) = d := by
  rw [← compDisc_assoc, compDisc_unitDisc_mul, hgh, compDisc_unitDisc_left]

end Discs

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  [ContinuousMul G] {ρ : G →* (E ≃ₗᵢ[ℝ] E)} {hρ : Continuous fun p : G × E => ρ p.1 p.2}

variable (ρ hρ) in
/-- The object `n` of the category of operators. -/
abbrev discs (n : ℕ) : Operators ρ hρ := n

/-- The continuous family of operations of a simplex of a mapping object. -/
def familyOf {X Y : Operators ρ hρ} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d x

/-- The simplex of a mapping object with a given continuous family of operations. -/
def simplexOf {X Y : Operators ρ hρ} {d : SimplexCategoryᵒᵖ}
    (F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y)) : (sHom X Y).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).symm F

theorem familyOf_simplexOf {X Y : Operators ρ hρ} {d : SimplexCategoryᵒᵖ}
    (F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y)) : familyOf (simplexOf F) = F :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).apply_symm_apply F

theorem familyOf_ext {X Y : Operators ρ hρ} {d : SimplexCategoryᵒᵖ} {x y : (sHom X Y).obj d}
    (h : ∀ t, familyOf x t = familyOf y t) : x = y :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective (ContinuousMap.ext h)

/-- The family of a composite of simplices is the pointwise composite. -/
theorem familyOf_sComp {X Y Z : Operators ρ hρ} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf (CoherentNerve.sComp x y) t = familyOf x t ≫ familyOf y t := by
  have hc : sHomComp X Y Z = Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)) ≫ TopCat.toSSet.map (eComp TopCat X Y Z) := rfl
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (x, y)
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  change familyOf ((sHomComp X Y Z).app d (x, y)) t = _
  rw [hc]
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w t) = _
  rw [← h1, ← h2]
  rfl

/-- The family of the constant simplex at an operation is constant. -/
theorem familyOf_constSimplex {X Y : Operators ρ hρ} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [Operators.homEquiv'_eq]
  rfl

/-- A simplex lies over a map of pointed sets exactly when each of its operations does. -/
theorem over_indexFunctor_iff {X Y : Operators ρ hρ}
    (γ : (Operators.indexFunctor ρ hρ).obj X ⟶ (Operators.indexFunctor ρ hρ).obj Y)
    {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    CoherentNerve.Over (Operators.indexFunctor ρ hρ) γ x ↔
      ∀ t, (Operators.indexFunctor ρ hρ).map (familyOf x t) = γ := by
  have hv : ∀ i : Fin (d.unop.len + 1),
      (Operators.indexFunctor ρ hρ).map ((homEquiv' X Y).symm
        ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
      (Operators.indexFunctor ρ hρ).map (familyOf x
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) default)) := fun i => by
    rw [Operators.homEquiv'_symm_eq]
    rfl
  constructor
  · intro h t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hloc : IsLocallyConstant fun t => (Operators.indexFunctor ρ hρ).map (familyOf x t) :=
      Operators.isLocallyConstant_indexFunctor_map.comp_continuous (familyOf x).continuous
    rw [hloc.apply_eq_of_preconnectedSpace t
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default), ← hv 0]
    exact h 0
  · intro h i
    rw [hv i]
    exact h _

omit [Group G] [ContinuousMul G] in
/-- A family of operations is continuous if what its members do to each disc is. -/
theorem continuous_mk {A : Type*} [TopologicalSpace A] {m n : ℕ}
    (f : A → Operation E G (Fin m) (Fin n))
    (hf : ∀ i, Continuous fun a => Operation.code ((f a).slot i)) : Continuous f :=
  Operation.isInducing_code_slot.continuous_iff.2 (continuous_pi hf)

/-- What the operations of a simplex do to a disc is continuous. -/
theorem continuous_code {m n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (sHom (discs ρ hρ m) (discs ρ hρ n)).obj d) (i : Fin m) :
    Continuous fun t => Operation.code ((familyOf x t).slot i) :=
  (continuous_apply i).comp (Operation.isInducing_code_slot.continuous.comp (familyOf x).continuous)

section Inert

variable {m n : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of n) (hα : FinPtd.IsInert α)

include hα in
/-- The lift of an inert map of pointed sets that keeps discs by the identity. -/
def inertOperation : Operation E G (Fin m) (Fin n) :=
  ⟨fun i => (α i).map fun j => (j, unitDisc E, 1), fun i i' j d d' hne h h' => by
    obtain ⟨_, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨_, h₁', h₂'⟩ := Option.map_eq_some_iff.1 h'
    cases h₂
    cases h₂'
    exact (hne ((hα j).unique h₁ h₁')).elim⟩

omit [TopologicalSpace G] [ContinuousMul G] in
theorem index_inertOperation :
    (inertOperation (E := E) (G := G) α hα).index = α := by
  funext i
  simp only [Operation.index, inertOperation, Option.map_map]
  rcases α i <;> rfl

omit [TopologicalSpace G] [ContinuousMul G] in
theorem slot_comp_unitDisc {S T : Type*} (c : Operation E G S T) (s : S) :
    (c.slot s).map (fun y => (y.1, compDisc ρ y.2 (unitDisc E, 1))) = c.slot s := by
  simp [compDisc_unitDisc_right]

/-- The lift of an inert map is strictly coCartesian for the map of pointed sets. -/
theorem isStrictlyCoCartesian_inertOperation :
    CoherentNerve.IsStrictlyCoCartesian (Operators.indexFunctor ρ hρ) (X := discs ρ hρ m)
      (Y := discs ρ hρ n) (inertOperation α hα) := by
  intro Z β d x hx
  rw [over_indexFunctor_iff] at hx
  choose pre hpre huniq using fun j => hα j
  have hpre_inj : Function.Injective pre := fun j j' h =>
    Option.some_injective _ ((hpre j).symm.trans ((congrArg α h).trans (hpre j')))
  let y : stdSimplex ℝ (Fin (d.unop.len + 1)) → (discs ρ hρ n ⟶ Z) := fun t =>
    ⟨fun j => (familyOf x t).slot (pre j), fun j j' l c c' hne h h' =>
      (familyOf x t).apart (pre j) (pre j') l c c' (hpre_inj.ne hne) h h'⟩
  have hy : Continuous y := continuous_mk y fun j => continuous_code x (pre j)
  have hxi : ∀ t i, (familyOf x t).index i = (α i).bind β := fun t i =>
    (congrFun (hx t) i).trans
      (congrArg (fun γ => (γ i).bind β) (index_inertOperation (E := E) (G := G) α hα))
  refine ⟨simplexOf ⟨y, hy⟩, ⟨?_, familyOf_ext fun t => ?_⟩, fun y' hy' => familyOf_ext fun t => ?_⟩
  · rw [over_indexFunctor_iff]
    intro t
    rw [familyOf_simplexOf]
    funext j
    exact (hxi t (pre j)).trans (by rw [hpre j]; rfl)
  · rw [familyOf_sComp, familyOf_constSimplex, familyOf_simplexOf]
    refine Operation.ext (funext fun i => ?_)
    change ((α i).map fun j => (j, unitDisc E, (1 : G))).bind (fun x => ((y t).slot x.1).map _) =
      (familyOf x t).slot i
    rcases hi : α i with _ | j
    · exact (Option.map_eq_none_iff.1
        (show (familyOf x t).index i = none by rw [hxi t i, hi]; rfl)).symm
    · refine (slot_comp_unitDisc (ρ := ρ) (y t) j).trans ?_
      exact congrArg _ (huniq j i hi).symm
  · rw [familyOf_simplexOf]
    refine Operation.ext (funext fun j => ?_)
    change (familyOf y' t).slot j = (familyOf x t).slot (pre j)
    rw [← hy'.2, familyOf_sComp, familyOf_constSimplex]
    change _ = ((α (pre j)).map fun j => (j, unitDisc E, (1 : G))).bind
      (fun x => ((familyOf y' t).slot x.1).map _)
    rw [hpre j]
    exact (slot_comp_unitDisc (ρ := ρ) _ j).symm

end Inert

section Projections

variable {n : ℕ}

/-- The operation that puts the disc `i` into one disc by `d` and forgets the others. -/
def single (i : Fin n) (d : LittleDisk E × G) : Operation E G (Fin n) (Fin 1) :=
  ⟨fun j => if j = i then some (0, d) else none, fun j j' l d' d'' hne h h' => by
    rw [Option.ite_none_right_eq_some] at h h'
    exact (hne (h.1.trans h'.1.symm)).elim⟩

omit [Group G] [TopologicalSpace G] [ContinuousMul G] in
theorem index_single (i : Fin n) (d : LittleDisk E × G) :
    (single i d).index = FinPtd.rho.{0} n i := by
  funext j
  simp only [Operation.index, single, FinPtd.rho]
  split_ifs <;> rfl

omit [Group G] [TopologicalSpace G] [ContinuousMul G] in
/-- An operation over a projection puts one disc into one disc. -/
theorem exists_eq_single {i : Fin n} {f : Operation E G (Fin n) (Fin 1)}
    (hf : f.index = FinPtd.rho.{0} n i) : ∃ d, f = single i d := by
  have h (j) : f.index j = FinPtd.rho.{0} n i j := congrFun hf j
  obtain ⟨⟨l, d⟩, hd, hl⟩ := Option.map_eq_some_iff.1
    ((h i).trans (show FinPtd.rho.{0} n i i = some 0 from if_pos rfl))
  refine ⟨d, Operation.ext (funext fun j => ?_)⟩
  change f.slot j = if j = i then some (0, d) else none
  split_ifs with hj
  · rw [hj, hd, Subsingleton.elim l 0]
  · exact Option.map_eq_none_iff.1 ((h j).trans (if_neg hj))

omit [TopologicalSpace G] [ContinuousMul G] in
/-- A disc followed by a projection. -/
theorem slot_single_map (i j : Fin n) (γ : G) (c : LittleDisk E × G) :
    ((single i (unitDisc E, γ)).slot j).map (fun y => (y.1, compDisc ρ y.2 c)) =
      if j = i then some (0, compDisc ρ (unitDisc E, γ) c) else none := by
  simp only [single]
  split_ifs <;> rfl

omit [Group G] [ContinuousMul G] in
theorem continuous_single (i : Fin n) :
    Continuous fun d : LittleDisk E × G => single i d := by
  refine continuous_mk _ fun j => ?_
  by_cases hj : j = i
  · simp only [single, hj, if_true]
    exact continuous_inr.comp
      (continuous_sigmaMk (σ := fun _ : Fin 1 => LittleDisk E × G) (i := 0))
  · simp only [single, if_neg hj]
    exact continuous_const

omit [Group G] [TopologicalSpace G] [ContinuousMul G] in
/-- Every little disc is joined to the unit disc by a path of little discs. -/
theorem joined_unitDisc (d : LittleDisk E) : Joined (unitDisc E) d := by
  have hd := d.radius_add_norm_le
  refine ⟨⟨⟨fun s => ⟨(1 - (s : ℝ)) + s * d.radius, (s : ℝ) • d.centre, ?_, ?_, fun h => ?_⟩, ?_⟩,
    ?_, ?_⟩⟩
  · rcases eq_or_lt_of_le s.2.2 with h | h
    · rw [h]
      linarith [d.radius_pos]
    · nlinarith [mul_nonneg s.2.1 d.radius_pos.le]
  · rw [norm_smul, Real.norm_of_nonneg s.2.1]
    nlinarith [s.2.1, mul_le_mul_of_nonneg_left hd s.2.1]
  · rw [d.radius_eq_one h]
    ring
  · exact continuous_induced_rng.2 (Continuous.prodMk (by fun_prop) (by fun_prop))
  · exact LittleDisk.ext (show (1 - (0 : ℝ)) + 0 * d.radius = 1 by ring) (zero_smul ℝ d.centre)
  · exact LittleDisk.ext (show (1 - (1 : ℝ)) + 1 * d.radius = d.radius by ring)
      (one_smul ℝ d.centre)

omit [Group G] [ContinuousMul G] in
/-- Two operations over one projection with the same frame are joined by a path of operations. -/
theorem joined_single (i : Fin n) (d : LittleDisk E × G) :
    Joined (single i (unitDisc E, d.2)) (single i d) :=
  (joined_unitDisc d.1).map ((continuous_single i).comp (continuous_id.prodMk continuous_const))

variable (ρ hρ) in
/-- The operation `single i d` as a morphism. -/
abbrev singleHom (i : Fin n) (d : LittleDisk E × G) : discs ρ hρ n ⟶ discs ρ hρ 1 :=
  single i d

/-- Composition with projections out of `n` discs identifies the simplices of operations over `β`
with the families of simplices of operations over the composites of `β` with the `ρ^i`. -/
theorem existsUnique_comp_single (γ : Fin n → G) (Z : Operators ρ hρ)
    (β : (Operators.indexFunctor ρ hρ).obj Z ⟶ (Operators.indexFunctor ρ hρ).obj (discs ρ hρ n))
    (d : SimplexCategoryᵒᵖ) (g : Fin n → (sHom Z (discs ρ hρ 1)).obj d)
    (hg : ∀ i, CoherentNerve.Over (Operators.indexFunctor ρ hρ)
      (β ≫ (Operators.indexFunctor ρ hρ).map (singleHom ρ hρ i (unitDisc E, γ i))) (g i)) :
    ∃! f : (sHom Z (discs ρ hρ n)).obj d, CoherentNerve.Over (Operators.indexFunctor ρ hρ) β f ∧
      ∀ i, CoherentNerve.sComp f
        (CoherentNerve.constSimplex (singleHom ρ hρ i (unitDisc E, γ i)) d) = g i := by
  simp only [over_indexFunctor_iff] at hg ⊢
  have hgi : ∀ i t a, (familyOf (g i) t).index a = (β a).bind (FinPtd.rho.{0} n i) :=
    fun i t a => (congrFun (hg i t) a).trans
      (congrArg (fun γ => (β a).bind γ) (index_single i (unitDisc E, γ i)))
  have hslot {j t a} (hβ : β a = some j) : ∃ x, (familyOf (g j) t).slot a = some (0, x) := by
    obtain ⟨⟨l, x⟩, hx, hl⟩ := Option.map_eq_some_iff.1
      ((hgi j t a).trans (by rw [hβ]; exact if_pos rfl : _ = some (0 : Fin 1)))
    exact ⟨x, hx.trans (by rw [Subsingleton.elim l 0])⟩
  have hnone {i t a} (h : (β a).bind (FinPtd.rho.{0} n i) = none) :
      (familyOf (g i) t).slot a = none := Option.map_eq_none_iff.1 ((hgi i t a).trans h)
  let F (i : Fin n) (x : Option (Fin 1 × LittleDisk E × G)) : Option (Fin n × LittleDisk E × G) :=
    x.map fun x => (i, compDisc ρ (unitDisc E, (γ i)⁻¹) x.2)
  have key {t a l c} (h : ((β a).bind fun i => F i ((familyOf (g i) t).slot a)) = some (l, c)) :
      ∃ x, (familyOf (g l) t).slot a = some (0, x) ∧ compDisc ρ (unitDisc E, (γ l)⁻¹) x = c := by
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, hx⟩ := hslot (t := t) hi
    rw [hx] at h
    cases h
    exact ⟨x, hx, rfl⟩
  let y : stdSimplex ℝ (Fin (d.unop.len + 1)) → (Z ⟶ discs ρ hρ n) := fun t =>
    ⟨fun a => (β a).bind fun i => F i ((familyOf (g i) t).slot a), fun a a' l c c' hne h h' => by
      obtain ⟨x, hx, rfl⟩ := key h
      obtain ⟨x', hx', rfl⟩ := key h'
      exact apart_compDisc ρ _ ((familyOf (g l) t).apart a a' 0 x x' hne hx hx')⟩
  have hy : Continuous y := by
    refine continuous_mk y fun a => ?_
    change Continuous fun t => Operation.code ((β a).bind fun i => F i ((familyOf (g i) t).slot a))
    rcases β a with _ | i
    · exact continuous_const
    · have h : Continuous fun x : Unit ⊕ (Σ _ : Fin 1, LittleDisk E × G) =>
          (x.map id fun x => ⟨i, compDisc ρ (unitDisc E, (γ i)⁻¹) x.2⟩ :
            Unit ⊕ (Σ _ : Fin n, LittleDisk E × G)) :=
        continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk.comp
          ((Operation.continuous_compDisc hρ).comp (continuous_const.prodMk continuous_id)))
      refine (h.comp (continuous_code (g i) a)).congr fun t => ?_
      change Sum.map _ _ (Operation.code ((familyOf (g i) t).slot a)) =
        Operation.code (F i ((familyOf (g i) t).slot a))
      rcases (familyOf (g i) t).slot a <;> rfl
  refine ⟨simplexOf ⟨y, hy⟩, ⟨fun t => ?_, fun i => familyOf_ext fun t => ?_⟩, fun f hf =>
    familyOf_ext fun t => ?_⟩
  · rw [familyOf_simplexOf]
    funext a
    change ((β a).bind fun i => F i ((familyOf (g i) t).slot a)).map Prod.fst = β a
    rcases hβ : β a with _ | i
    · rfl
    · obtain ⟨x, hx⟩ := hslot (t := t) hβ
      rw [Option.bind_some, hx]
      rfl
  · rw [familyOf_sComp, familyOf_constSimplex, familyOf_simplexOf]
    refine Operation.ext (funext fun a => ?_)
    change ((β a).bind fun j => F j ((familyOf (g j) t).slot a)).bind
      (fun x => ((single i (unitDisc E, γ i)).slot x.1).map _) = (familyOf (g i) t).slot a
    rcases hβ : β a with _ | j
    · exact (hnone (by rw [hβ]; rfl)).symm
    · obtain ⟨x, hx⟩ := hslot (t := t) hβ
      rw [Option.bind_some, hx]
      refine (slot_single_map i j (γ i) (compDisc ρ (unitDisc E, (γ j)⁻¹) x)).trans ?_
      by_cases hji : j = i
      · subst hji
        exact (if_pos rfl).trans ((congrArg (fun x => some ((0 : Fin 1), x))
          (compDisc_unitDisc_cancel ρ (mul_inv_cancel (γ j)) x)).trans hx.symm)
      · exact (if_neg hji).trans (hnone (by rw [hβ]; exact if_neg hji)).symm
  · rw [familyOf_simplexOf]
    refine Operation.ext (funext fun a => ?_)
    change (familyOf f t).slot a = (β a).bind fun j => F j ((familyOf (g j) t).slot a)
    rcases hβ : β a with _ | j
    · exact Option.map_eq_none_iff.1 ((congrFun (hf.1 t) a).trans hβ)
    · obtain ⟨⟨j', c⟩, hc, hj⟩ := Option.map_eq_some_iff.1 ((congrFun (hf.1 t) a).trans hβ)
      obtain rfl : j' = j := hj
      have h : (familyOf (g j') t).slot a = some (0, compDisc ρ (unitDisc E, γ j') c) := by
        rw [← hf.2 j', familyOf_sComp, familyOf_constSimplex]
        change ((familyOf f t).slot a).bind (fun x => ((single j' (unitDisc E, γ j')).slot x.1).map
          fun y => (y.1, compDisc ρ y.2 x.2)) = _
        rw [hc]
        exact (slot_single_map j' j' (γ j') c).trans (if_pos rfl)
      change (familyOf f t).slot a = F j' ((familyOf (g j') t).slot a)
      rw [h, hc]
      exact congrArg (fun x => some (j', x))
        (compDisc_unitDisc_cancel ρ (inv_mul_cancel (γ j')) c).symm

/-- Any family of edges over the projections exhibits `n` discs as a product. -/
theorem isRelativeProduct_single (c : Fin n → LittleDisk E × G) :
    IsRelativeProduct (operad.proj ρ hρ) (operad.vertex ρ hρ n)
      fun i => operad.edge ρ hρ (single i (c i)) := by
  have (X Y : Operators ρ hρ) : SSet.KanComplex (sHom X Y) :=
    TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Y))
  refine FoundationalLemmas.CoherentNerve.isRelativeProduct_ofNerve (Operators.indexFunctor ρ hρ)
    (Operators.isConstantOnEdges_indexFunctor ρ hρ) (operad.proj ρ hρ) (fun _ _ => rfl)
    (X := discs ρ hρ n) (Y := fun _ => discs ρ hρ 1)
    (fun i => singleHom ρ hρ i (unitDisc E, (c i).2)) (fun i => singleHom ρ hρ i (c i))
    (fun i => ?_) (existsUnique_comp_single fun i => (c i).2)
  rw [Operators.homEquiv'_eq, Operators.homEquiv'_eq]
  exact (FactorizationHomology.exists_edge_toSSet_iff_joined
    (TopCat.of (Operation E G (Fin n) (Fin 1))) _ _).2 (joined_single i (c i))

end Projections

/-- The edge of an inert lift is coCartesian. -/
theorem isCoCartesianEdge_inertOperation {m n : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of n)
    (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge (operad.proj ρ hρ) (operad.edge ρ hρ (inertOperation α hα)) :=
  have (Z : Operators ρ hρ) : SSet.KanComplex (sHom (discs ρ hρ m) Z) :=
    TopCat.kanComplex_toSSet_obj (TopCat.of (discs ρ hρ m ⟶ Z))
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Operators.indexFunctor ρ hρ)
    (Operators.isConstantOnEdges_indexFunctor ρ hρ) (operad.proj ρ hρ) (fun _ _ => rfl)
    _ (isStrictlyCoCartesian_inertOperation α hα)

variable (ρ hρ) in
/-- **The little discs with frames form an ∞-operad.** -/
theorem isInfinityOperad_proj : IsInfinityOperad (operad.proj ρ hρ) := by
  have (X Y : Operators ρ hρ) : SSet.KanComplex (sHom X Y) :=
    TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Y))
  refine ⟨CoherentNerve.quasicategory_simplicialNerve, fun x g hi hg => ?_, fun n x e hx he => ?_,
    fun n c hc => ?_⟩
  · obtain ⟨m, rfl⟩ := operad.bijective_vertex.2 x
    obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a = FinPtd.of m :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) hg
    obtain ⟨l⟩ := b
    exact ⟨operad.edge ρ hρ (inertOperation α hi), operad.δ_one_edge _,
      (operad.proj_edge _).trans (congrArg ComposableArrows.mk₁ (index_inertOperation α hi)),
      isCoCartesianEdge_inertOperation α hi⟩
  · obtain ⟨m, rfl⟩ := operad.bijective_vertex.2 x
    obtain rfl : m = n := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card)
      ((operad.proj_vertex m).symm.trans hx)
    have h (i) : ∃ c, e i = operad.edge ρ hρ (single i c) := by
      obtain ⟨k, l, f, hf⟩ := operad.exists_eq_edge (e i)
      obtain rfl : k = m := operad.bijective_vertex.1
        ((operad.δ_one_edge f).symm.trans ((congrArg _ hf).symm.trans (he i).1))
      have h := (operad.proj_edge f).symm.trans ((congrArg _ hf).symm.trans (he i).2.1)
      obtain rfl : l = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 1).card) h
      obtain ⟨c, rfl⟩ := exists_eq_single (show f.index = FinPtd.rho.{0} k i from
        eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{0} 1 => s.hom) h))
      exact ⟨c, hf⟩
    choose c hc using h
    obtain rfl : e = fun i => operad.edge ρ hρ (single i (c i)) := funext hc
    exact isRelativeProduct_single c
  · have hi : ∀ i : Fin n, FinPtd.IsInert (FinPtd.rho.{0} n i) := fun i =>
      NFin.isInertEdge_rho n i
    refine ⟨operad.vertex ρ hρ n,
      fun i => operad.edge ρ hρ (inertOperation (FinPtd.rho.{0} n i) (hi i)), operad.proj_vertex n,
      fun i => ⟨operad.δ_one_edge _, ?_,
        (operad.proj_edge _).trans (congrArg ComposableArrows.mk₁ (index_inertOperation _ (hi i))),
        isCoCartesianEdge_inertOperation _ (hi i)⟩⟩
    obtain ⟨m, hm⟩ := operad.bijective_vertex.2 (c i)
    obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).card)
      ((operad.proj_vertex m).symm.trans ((congrArg _ hm).trans (hc i)))
    exact (operad.δ_zero_edge _).trans hm

end Published2.LittleDiscs
