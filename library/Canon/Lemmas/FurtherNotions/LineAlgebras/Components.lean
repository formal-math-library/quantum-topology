/-
The components of the disks of the line.
-/
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Canon.Lemmas.FurtherNotions.LineAlgebras.Intervals

/-!
# The components of the disks of the line

A disk of the line, a finite disjoint union of open intervals, is the union of its components.  The
family of the components of the members of a family of disks is the best approximation of that
family by a family of intervals: every morphism from a family of intervals factors through it.

## Main definitions and results

* `FurtherNotions.LineAlgebras.inclusion`: the families of intervals among the families of disks.
* `FurtherNotions.LineAlgebras.components`: the functor to the families of components.
* `FurtherNotions.LineAlgebras.counit`: the inclusion of the components.
-/

universe u

open CategoryTheory Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- The families of intervals among the families of disks. -/
def inclusion : IntervalFam ⥤ Fam.{u} (univ : Set ℝ) where
  obj X := X.toFam
  map f := Fam.homMk f.1 f.2
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R : IntervalFam} {X : Fam.{u} (univ : Set ℝ)}

/-- A morphism from a family of intervals to a family of disks *decomposes* the disks if every disk
is the union of the intervals over it and every interval lies over a disk. -/
def IsDecomposition (ε : R.toFam ⟶ X) : Prop :=
  (∀ a, ε.down.1 a ≠ none) ∧ ∀ i, ∀ x ∈ X.mem i, ∃ a, ε.down.1 a = some i ∧ x ∈ R.mem a

/-- An interval in a disk that is the union of the intervals over it lies in one of them. -/
theorem exists_subset_mem {ε : R.toFam ⟶ X} {i : Fin X.card}
    (hε : ∀ x ∈ X.mem i, ∃ a, ε.down.1 a = some i ∧ x ∈ R.mem a) {I : Set ℝ}
    (hI : IsBasic univ I) (h : I ⊆ X.mem i) : ∃ a, ε.down.1 a = some i ∧ I ⊆ R.mem a := by
  obtain ⟨-, hne, hc, -⟩ := hI
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, hxa⟩ := hε x (h hx)
  let W : Fin R.card → Set ℝ := fun b => {y | ε.down.1 b = some i ∧ y ∈ R.mem b}
  refine ⟨a, ha, fun y hy => (subset_of_isPreconnected_of_subset_iUnion (J := univ) (W := W)
    (fun b => ?_) (fun b b' hne => Set.disjoint_left.2 fun z hz hz' => ?_) hc.isPreconnected
    (fun y hy => mem_iUnion.2 (hε y (h hy))) hx ⟨ha, hxa⟩ hy).2⟩
  · by_cases hb : ε.down.1 b = some i
    · obtain ⟨O, hO, h⟩ := (R.interval b).2.2.2.2.1
      exact ⟨O, hO, (Set.ext fun y => and_iff_right hb).trans h⟩
    · exact ⟨∅, isOpen_empty, (Set.ext fun y => iff_of_false (fun h => hb h.1) fun h => h.1)⟩
  · exact Set.disjoint_left.1 (ε.down.2.1 b b' i hz.1 hz'.1 hne) hz.2 hz'.2

namespace IsDecomposition

variable {ε : R.toFam ⟶ X}

/-- The interval that contains a given one is unique. -/
theorem eq_of_subset {I : Set ℝ} (hI : I.Nonempty) {i : Fin X.card} {a b : Fin R.card}
    (ha : ε.down.1 a = some i) (hb : ε.down.1 b = some i) (h : I ⊆ R.mem a) (h' : I ⊆ R.mem b) :
    a = b := by
  obtain ⟨x, hx⟩ := hI
  by_contra hne
  exact Set.disjoint_left.1 (ε.down.2.1 a b i ha hb hne) (h hx) (h' hx)

/-- Every morphism from a family of intervals factors uniquely through a decomposition. -/
theorem existsUnique (hε : IsDecomposition ε) {Y : IntervalFam} (f : Y.toFam ⟶ X) :
    ∃! g : Y ⟶ R, inclusion.map g ≫ ε = f := by
  classical
  let P : Fin Y.card → Fin R.card → Prop := fun y a =>
    f.down.1 y = ε.down.1 a ∧ Y.mem y ⊆ R.mem a
  have hP : ∀ {y a b}, P y a → P y b → a = b := fun {y a b} ha hb => by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hε.1 a)
    exact eq_of_subset (Y.nonempty_mem y) hi (hb.1.symm.trans (ha.1.trans hi)) ha.2 hb.2
  have hP' : ∀ y i, f.down.1 y = some i → ∃ a, P y a := fun y i hi => by
    obtain ⟨a, ha, h⟩ := exists_subset_mem (hε.2 i) (Y.interval y).2 (f.down.2.2 y i hi)
    exact ⟨a, hi.trans ha.symm, h⟩
  let γ : Fin Y.card → Option (Fin R.card) := fun y =>
    if h : ∃ a, P y a then some h.choose else none
  have hγ : ∀ y a, γ y = some a ↔ P y a := fun y a => by
    by_cases h : ∃ a, P y a
    · rw [show γ y = some h.choose from dif_pos h, Option.some_inj]
      exact ⟨fun h' => h' ▸ h.choose_spec, hP h.choose_spec⟩
    · rw [show γ y = none from dif_neg h]
      exact iff_of_false (Option.some_ne_none a).symm fun h' => h ⟨a, h'⟩
  have hfac : ∀ (γ' : Fin Y.card → Option (Fin R.card)) (y), (∀ a, γ' y = some a → P y a) →
      (∀ a, P y a → γ' y = some a) → (γ' y).bind ε.down.1 = f.down.1 y := fun γ' y h h' => by
    refine Option.ext fun i => Option.bind_eq_some_iff.trans
      ⟨fun ⟨a, ha, hi⟩ => (h a ha).1.trans hi, fun hi => ?_⟩
    obtain ⟨a, ha⟩ := hP' y i hi
    exact ⟨a, h' a ha, ha.1.symm.trans hi⟩
  refine ⟨⟨γ, fun y y' a hy hy' hne => ?_, fun y a hy => ((hγ y a).1 hy).2⟩,
    Fam.hom_ext (funext fun y => hfac γ y (fun a => (hγ y a).1) fun a => (hγ y a).2),
    fun g hg => Subtype.ext (funext fun y => Option.ext fun a => ?_)⟩
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hε.1 a)
    exact f.down.2.1 y y' i (((hγ y a).1 hy).1.trans hi) (((hγ y' a).1 hy').1.trans hi) hne
  · have hgP : ∀ b, g.1 y = some b → P y b := fun b hb =>
      ⟨(congrFun (congrArg (fun k : Y.toFam ⟶ X => k.down.1) hg) y).symm.trans
        ((congrArg (Option.bind · ε.down.1) hb).trans rfl), g.2.2 y b hb⟩
    rw [hγ]
    refine ⟨hgP a, fun ha => ?_⟩
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hε.1 a)
    have h : (g.1 y).bind ε.down.1 = some i :=
      (congrFun (congrArg (fun k : Y.toFam ⟶ X => k.down.1) hg) y).trans (ha.1.trans hi)
    obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 h
    rw [hb, hP (hgP b hb) ha]

/-- Two decompositions are the same up to the numbering of the intervals. -/
theorem exists_iso {R' : IntervalFam} {ε' : R'.toFam ⟶ X} (hε : IsDecomposition ε)
    (hε' : IsDecomposition ε') : ∃ u : R ≅ R', inclusion.map u.hom ≫ ε' = ε := by
  obtain ⟨u, hu, -⟩ := hε'.existsUnique ε
  obtain ⟨v, hv, -⟩ := hε.existsUnique ε'
  refine ⟨⟨u, v, (hε.existsUnique ε).unique ?_ (Category.id_comp ε),
    (hε'.existsUnique ε').unique ?_ (Category.id_comp ε')⟩, hu⟩
  · exact (Category.assoc (inclusion.map u) (inclusion.map v) ε).trans
      ((congrArg (inclusion.map u ≫ ·) hv).trans hu)
  · exact (Category.assoc (inclusion.map v) (inclusion.map u) ε').trans
      ((congrArg (inclusion.map v ≫ ·) hu).trans hv)

end IsDecomposition

/-- A family of disks is decomposed by the family of the components of its members. -/
theorem exists_isDecomposition (X : Fam.{u} (univ : Set ℝ)) :
    ∃ (R : IntervalFam) (ε : R.toFam ⟶ X), IsDecomposition ε := by
  choose k I hI hd hU using fun i => (X.down.2 i).2
  let e := finSigmaFinEquiv (n := k)
  let R : IntervalFam := ⟨_, fun a => ⟨I (e.symm a).1 (e.symm a).2, hI _ _⟩⟩
  have hR : ∀ p, R.mem (e p) = I p.1 p.2 := fun p =>
    congrArg (fun p : Σ i, Fin (k i) => I p.1 p.2) (e.symm_apply_apply p)
  have hsub : ∀ i c, I i c ⊆ X.mem i := fun i c => (subset_iUnion (I i) c).trans (hU i).superset
  refine ⟨R, Fam.homMk (fun a => some (e.symm a).1) ⟨fun a b i ha hb hne => ?_, fun a i ha => ?_⟩,
    fun a => Option.some_ne_none _, fun i x hx => ?_⟩
  · obtain ⟨⟨i', c⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective b
    simp only [Equiv.symm_apply_apply, Option.some_inj] at ha hb
    subst ha hb
    change Disjoint (R.mem _) (R.mem _)
    rw [hR, hR]
    exact hd _ fun h => hne (congrArg e (congrArg (Sigma.mk _) h))
  · obtain rfl := Option.some_inj.1 ha
    exact hsub _ _
  · obtain ⟨c, hc⟩ := mem_iUnion.1 ((hU i).subset hx)
    exact ⟨e ⟨i, c⟩, congrArg (some ·.1) (e.symm_apply_apply _), (hR ⟨i, c⟩).superset hc⟩

/-- A family of intervals is given by its members. -/
theorem toFam_injective : Function.Injective (IntervalFam.toFam.{u}) := by
  rintro ⟨k, I⟩ ⟨l, J⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (ULift.up_injective h)
  refine congrArg (IntervalFam.mk k) (funext fun i => Subtype.ext ?_)
  exact congrArg (fun U : {U : Set ℝ // IsDiscLike univ U} => U.1) (congrFun (eq_of_heq h) i)

/-- The components can be chosen so that the components of a family of intervals are its members. -/
theorem exists_isDecomposition_of_eq (X : Fam.{u} (univ : Set ℝ)) :
    ∃ (R : IntervalFam) (ε : R.toFam ⟶ X), IsDecomposition ε ∧
      ∀ (S : IntervalFam) (_ : S.toFam = X), ∃ h' : R.toFam = X, R = S ∧ ε = eqToHom h' := by
  by_cases h : ∃ S : IntervalFam, S.toFam = X
  · obtain ⟨S, rfl⟩ := h
    exact ⟨S, 𝟙 _, ⟨fun a => Option.some_ne_none a, fun i x hx => ⟨i, rfl, hx⟩⟩,
      fun S' h => ⟨rfl, (toFam_injective h).symm, rfl⟩⟩
  · obtain ⟨R, ε, hε⟩ := exists_isDecomposition X
    exact ⟨R, ε, hε, fun S hS => (h ⟨S, hS⟩).elim⟩

/-- The family of the components of the members of a family of disks. -/
def componentFam (X : Fam.{u} (univ : Set ℝ)) : IntervalFam :=
  (exists_isDecomposition_of_eq X).choose

/-- The inclusion of the components. -/
def ofComponents (X : Fam.{u} (univ : Set ℝ)) : (componentFam X).toFam ⟶ X :=
  (exists_isDecomposition_of_eq X).choose_spec.choose

theorem isDecomposition_ofComponents (X : Fam.{u} (univ : Set ℝ)) :
    IsDecomposition (ofComponents X) :=
  (exists_isDecomposition_of_eq X).choose_spec.choose_spec.1

theorem componentFam_toFam (S : IntervalFam) : componentFam S.toFam.{u} = S :=
  ((exists_isDecomposition_of_eq S.toFam).choose_spec.choose_spec.2 S rfl).choose_spec.1

theorem ofComponents_toFam (S : IntervalFam) :
    ofComponents S.toFam.{u} = eqToHom (congrArg IntervalFam.toFam (componentFam_toFam S)) :=
  ((exists_isDecomposition_of_eq S.toFam).choose_spec.choose_spec.2 S rfl).choose_spec.2

/-- A morphism of families of disks sends every component to the component that contains it. -/
theorem existsUnique_componentsMap {X Y : Fam.{u} (univ : Set ℝ)} (f : X ⟶ Y) :
    ∃! g : componentFam X ⟶ componentFam Y, inclusion.map g ≫ ofComponents Y = ofComponents X ≫ f :=
  (isDecomposition_ofComponents Y).existsUnique (ofComponents X ≫ f)

/-- The functor that sends a family of disks to the family of the components of its members. -/
def components : Fam.{u} (univ : Set ℝ) ⥤ IntervalFam where
  obj := componentFam
  map f := (existsUnique_componentsMap f).choose
  map_id X := ((existsUnique_componentsMap (𝟙 X)).choose_spec.2 (𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)).symm
  map_comp {X Y Z} f g := by
    have hf := (existsUnique_componentsMap f).choose_spec.1
    have hg := (existsUnique_componentsMap g).choose_spec.1
    refine ((existsUnique_componentsMap (f ≫ g)).choose_spec.2 _ ?_).symm
    exact (Category.assoc (inclusion.map _) (inclusion.map _) (ofComponents Z)).trans
      ((congrArg (inclusion.map _ ≫ ·) hg).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) hf).trans (Category.assoc _ _ _))))

/-- The inclusion of the components is natural. -/
def counit : components.{u} ⋙ inclusion ⟶ 𝟭 (Fam.{u} (univ : Set ℝ)) where
  app := ofComponents
  naturality _ _ f := (existsUnique_componentsMap f).choose_spec.1

theorem components_map_eq {X Y : Fam.{u} (univ : Set ℝ)} (f : X ⟶ Y)
    (g : componentFam X ⟶ componentFam Y)
    (h : inclusion.map g ≫ ofComponents Y = ofComponents X ≫ f) :
    components.map f = g :=
  ((existsUnique_componentsMap f).choose_spec.2 g h).symm

/-- The components of a family of intervals are its members. -/
theorem inclusion_comp_components : inclusion.{u} ⋙ components = 𝟭 IntervalFam := by
  have h : ∀ S : IntervalFam, ofComponents S.toFam.{u} =
      inclusion.map (eqToHom (componentFam_toFam S)) := fun S =>
    (ofComponents_toFam S).trans (eqToHom_map inclusion _).symm
  refine CategoryTheory.Functor.ext componentFam_toFam fun S S' f => components_map_eq _ _ ?_
  refine (congrArg (inclusion.map _ ≫ ·) (h S')).trans ((inclusion.map_comp _ _).symm.trans
    ((congrArg inclusion.map ?_).trans ((inclusion.map_comp _ _).trans
      (congrArg (· ≫ inclusion.map f) (h S).symm))))
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))))

/-! ### Components of disjoint unions -/

/-- A coCartesian edge of families of disks covers the members of its target. -/
theorem subset_pushMem_of_isCoCartesianEdge {J : Set ℝ} {X Y : Fam.{u} J} {f : X ⟶ Y}
    (he : IsCoCartesianEdge (IntervalOp.proj J) (ComposableArrows.mk₁ f)) (j : Fin Y.card) :
    Y.mem j ⊆ Fam.pushMem X f.down.1 j := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex
    (ComposableArrows.mk₁ (Fam.toPush X f.down.1 f.down.2.1)) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.mk₂ ((Fam.index J).map f) (𝟙 ((Fam.index J).obj Y)))
    ((nerve.δ₂_mk₂_eq _ _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
    ((nerve.δ₁_mk₂_eq _ _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  obtain ⟨A, B, E, p, q, rfl⟩ := ComposableArrows.mk₂_surjective σ
  obtain rfl : B = Y := congrArg (fun x : ComposableArrows (Fam.{u} J) 1 => x.obj 1) h₂
  obtain rfl : E = Fam.push X f.down.1 f.down.2.1 :=
    congrArg (fun x : ComposableArrows (Fam.{u} J) 1 => x.obj 1) h₁
  have h₀ := congr_arg_heq (fun x : ComposableArrows FinPtd.{u + 1} 2 => x.map' 1 2) hσ
  have hq : q.down.1 = some := eq_of_heq h₀
  exact q.down.2.2 j j (congrFun hq j)

/-- When the members of a family of disks are unions of those of another, every component of the
first is a component of the second. -/
theorem isInert_components_map {X Y : Fam.{u} (univ : Set ℝ)} (f : X ⟶ Y)
    (hf : ∀ j, Y.mem j ⊆ Fam.pushMem X f.down.1 j) :
    ∀ b, ∃! a, (components.map f).1 a = some b := by
  intro b
  have hY := isDecomposition_ofComponents Y
  have hX := isDecomposition_ofComponents X
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hY.1 b)
  have hfac : ∀ a, ((components.map f).1 a).bind (ofComponents Y).down.1 =
      ((ofComponents X).down.1 a).bind f.down.1 := fun a => congrFun
    (congrArg (fun k : (componentFam X).toFam ⟶ Y => k.down.1) (counit.naturality f)) a
  obtain ⟨a, ha, hba⟩ := exists_subset_mem (ε := ofComponents X ≫ f) (i := j) (fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hf j hx)
    obtain ⟨a, ha, hxa⟩ := hX.2 i x hxi
    exact ⟨a, (congrArg (Option.bind · f.down.1) ha).trans hi, hxa⟩) ((componentFam Y).interval b).2
      ((ofComponents Y).down.2.2 b j hj)
  obtain ⟨b', hb', hbj⟩ := Option.bind_eq_some_iff.1 ((hfac a).trans ha)
  obtain rfl : b' = b := IsDecomposition.eq_of_subset ((componentFam Y).nonempty_mem b) hbj hj
    (hba.trans ((components.map f).2.2 a b' hb')) subset_rfl
  refine ⟨a, hb', fun a' ha' => ?_⟩
  obtain ⟨x, hx⟩ := (componentFam X).nonempty_mem a'
  by_contra hne
  exact Set.disjoint_left.1 ((components.map f).2.1 a' a b' ha' hb' hne) hx
    (hba ((components.map f).2.2 a' b' ha' hx))

end FurtherNotions.LineAlgebras

end
