/-
The maps in the cohomology of classifying spaces are functorial.
-/
import Canon.Lemmas.SSet.Cochain
import Canon.TensorCat.Picard.KInvariantPullback
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The map that a monoidal functor induces in cohomology is functorial

A monoidal functor `F : K → K'` of categorical groups is a map `BK → BK'` of classifying spaces.
Composites of functors are composites of these maps, and isomorphic functors are homotopic maps.

* `FurtherTheory.FourthInvariant.Simplex.transport`: a simplex with its edges replaced by isomorphic
  objects.
* `FurtherTheory.FourthInvariant.Simplex.mixed`: the simplices on the prism between the images under
  two isomorphic functors.
* `FurtherTheory.FourthInvariant.classifyingCohomology.map_comp`: a composite pulls a class back in
  two steps.
* `FurtherTheory.FourthInvariant.classifyingCohomology.map_eq_of_iso`: isomorphic functors induce
  the same map.
* `FurtherTheory.FourthInvariant.barClass_map`: for a homomorphism of groups it is the map of group
  cohomology.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory IsCategoricalGroup groupCohomology Simplicial
  Functor.LaxMonoidal

universe v u v' u' v'' u'' w t

section Functors

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [IsCategoricalGroup K']
  {K'' : Type u''} [Category.{v''} K''] [MonoidalCategory K''] [IsCategoricalGroup K'']

namespace Simplex

variable {ι : Type} [Preorder ι]

/-- Two simplices with the same edges and the same triangles are equal. -/
theorem ext_triangle {x y : Simplex K ι} (h : x.edge = y.edge)
    (h' : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), HEq (x.triangle p q) (y.triangle p q)) :
    x = y := by
  obtain ⟨e, t, _, _⟩ := x
  obtain ⟨e', t', _, _⟩ := y
  obtain rfl : e = e' := h
  congr
  funext i j l p q
  exact eq_of_heq (h' p q)

/-- A simplex with its edges replaced by isomorphic objects. -/
def transport (x : Simplex K ι) (e : ∀ i j : ι, i ≤ j → K)
    (φ : ∀ i j (p : i ≤ j), e i j p ≅ x.edge i j p) : Simplex K ι where
  edge := e
  triangle {i j l} p q :=
    ((φ i j p).hom ⊗ₘ (φ j l q).hom) ≫ x.triangle p q ≫ (φ i l (p.trans q)).inv
  triangle_assoc {i j l m} p q r := by
    have hl : (((φ i j p).hom ⊗ₘ (φ j l q).hom) ≫ x.triangle p q ≫ (φ i l (p.trans q)).inv) ▷
        e l m r ≫ ((φ i l (p.trans q)).hom ⊗ₘ (φ l m r).hom) =
          (((φ i j p).hom ⊗ₘ (φ j l q).hom) ⊗ₘ (φ l m r).hom) ≫ x.triangle p q ▷ x.edge l m r := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp
    have hr : e i j p ◁ (((φ j l q).hom ⊗ₘ (φ l m r).hom) ≫ x.triangle q r ≫
        (φ j m (q.trans r)).inv) ≫ ((φ i j p).hom ⊗ₘ (φ j m (q.trans r)).hom) =
          ((φ i j p).hom ⊗ₘ (φ j l q).hom ⊗ₘ (φ l m r).hom) ≫ x.edge i j p ◁ x.triangle q r := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp
    rw [reassoc_of% hl, reassoc_of% hr, ← associator_naturality_assoc,
      reassoc_of% x.triangle_assoc p q r]
  exists_unit i := by
    obtain ⟨U, hU⟩ := x.exists_unit i
    refine ⟨φ i i le_rfl ≪≫ U, ?_⟩
    simp [hU]

/-- The identity functor fixes each simplex. -/
theorem map_id (x : Simplex K ι) : map { toFunctor := 𝟭 K } x = x :=
  ext_triangle rfl fun _ _ => heq_of_eq (Category.id_comp _)

/-- A composite functor takes the image of the image of a simplex. -/
theorem map_comp (F : MonoidalFunctor K K') (F' : MonoidalFunctor K' K'') (x : Simplex K ι) :
    map { toFunctor := F.toFunctor ⋙ F'.toFunctor } x = map F' (map F x) :=
  ext_triangle rfl fun p q => heq_of_eq (by
    simp only [map, comp_μ, Functor.comp_map, Functor.map_comp, Category.assoc])

section Mixed

variable {F F' : MonoidalFunctor K K'} (e : F ≅ F')

variable (F F') in
/-- The value of `F` for `0` and of `F'` for `1`. -/
def mixedObj (a : Fin 2) (X : K) : K' :=
  match a with
  | 0 => F.obj X
  | 1 => F'.obj X

/-- These values are isomorphic to those of `F`. -/
def mixedIso (a : Fin 2) (X : K) : mixedObj F F' a X ≅ F.obj X :=
  match a with
  | 0 => Iso.refl _
  | 1 =>
    { hom := e.inv.hom.app X
      inv := e.hom.hom.app X
      hom_inv_id := congrArg (fun t => t.hom.app X) e.inv_hom_id
      inv_hom_id := congrArg (fun t => t.hom.app X) e.hom_inv_id }

/-- The image of a simplex whose edges take their values under `F` or `F'`, according to the label
of their first vertex. -/
def mixed (s : ι → Fin 2) (x : Simplex K ι) : Simplex K' ι :=
  (map F x).transport (fun i j p => mixedObj F F' (s i) (x.edge i j p))
    fun i j p => mixedIso e (s i) (x.edge i j p)

/-- With all labels `0` this is the image under `F`. -/
theorem mixed_zero (x : Simplex K ι) : mixed e (fun _ => 0) x = map F x := by
  refine ext_triangle rfl fun {i j l} p q => heq_of_eq ?_
  change ((𝟙 _) ⊗ₘ (𝟙 _)) ≫ (map F x).triangle p q ≫ 𝟙 _ = _
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- With all labels `1` it is that under `F'`. -/
theorem mixed_one (x : Simplex K ι) : mixed e (fun _ => 1) x = map F' x := by
  refine ext_triangle rfl fun {i j l} p q => heq_of_eq ?_
  change (e.inv.hom.app _ ⊗ₘ e.inv.hom.app _) ≫ (μ F.toFunctor _ _ ≫ F.map (x.triangle p q)) ≫
    e.hom.hom.app _ = μ F'.toFunctor _ _ ≫ F'.map (x.triangle p q)
  have h (X : K) : e.inv.hom.app X ≫ e.hom.hom.app X = 𝟙 _ :=
    congrArg (fun t => t.hom.app X) e.inv_hom_id
  rw [Category.assoc, NatTrans.naturality, NatTrans.IsMonoidal.tensor_assoc,
    tensorHom_comp_tensorHom_assoc, h, h, id_tensorHom_id, Category.id_comp]

end Mixed

end Simplex

namespace classifyingCohomology

variable (A : Type w) [AddCommGroup A] {n : ℕ}

/-- The identity functor induces the identity. -/
theorem map_id (κ : classifyingCohomology K A n) : map { toFunctor := 𝟭 K } A n κ = κ := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ κ
  exact congrArg mk (Subtype.ext (funext fun x => congrArg c.1 (Simplex.map_id x)))

/-- Along a composite a class is pulled back in two steps. -/
theorem map_comp (F : MonoidalFunctor K K') (F' : MonoidalFunctor K' K'')
    (κ : classifyingCohomology K'' A n) :
    map { toFunctor := F.toFunctor ⋙ F'.toFunctor } A n κ = map F A n (map F' A n κ) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ κ
  exact congrArg mk (Subtype.ext (funext fun x => congrArg c.1 (Simplex.map_comp F F' x)))

end classifyingCohomology

end Functors

section Homotopy

variable {K : Type (max w t)} [Category.{max w t} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [IsCategoricalGroup K']
  {F F' : MonoidalFunctor K K'} {A : Type w} [AddCommGroup A]

/-- A cochain of the nerve on the prism between the images under two isomorphic functors. -/
def prismOf (e : F ≅ F') {n : ℕ} (c : Cochain K' A n) :
    (classifyingSSet K ⊗ Δ[1] : SSet) _⦋n⦌ → ULift.{t} A :=
  fun p => ULift.up (c (Simplex.mixed e (fun i => p.2 i) p.1))

/-- The coboundary of that cochain is the one of the coboundary. -/
theorem coboundary_prismOf (e : F ≅ F') {n : ℕ} (c : Cochain K' A n) :
    SSet.coboundary (prismOf.{v', u', w, t} e c) =
      prismOf.{v', u', w, t} e (coboundary K' A n c) := by
  funext p
  apply ULift.down_injective
  refine (map_sum (AddEquiv.ulift (α := A)) _ _).trans ?_
  rfl

/-- **Isomorphic functors induce the same map in cohomology.** -/
theorem classifyingCohomology.map_eq_of_iso (e : F ≅ F') {n : ℕ}
    (κ : classifyingCohomology K' A n) : map F' A n κ = map F A n κ := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ κ
  have hc : SSet.coboundary (prismOf.{v', u', w, t} e c.1) = 0 := by
    rw [coboundary_prismOf, AddMonoidHom.mem_ker.1 c.2]
    rfl
  have ends (m : ℕ) (b : Cochain K' A m) (x : (classifyingSSet K) _⦋m⦌) :
      (SSet.pullCochain SSet.ι₁ (prismOf.{v', u', w, t} e b) -
        SSet.pullCochain SSet.ι₀ (prismOf.{v', u', w, t} e b)) x =
          ULift.up (b (Simplex.map F' x) - b (Simplex.map F x)) :=
    congrArg₂ (fun y z => ULift.up (b y - b z)) (Simplex.mixed_one e x) (Simplex.mixed_zero e x)
  refine sub_eq_zero.1 ((map_sub mk _ _).symm.trans
    ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)))
  cases n with
  | zero =>
    have key := SSet.prismCochain_coboundary_zero (prismOf.{v', u', w, t} e c.1)
    rw [hc, SSet.prismCochain_zero] at key
    refine AddSubgroup.mem_bot.2 (funext fun x => ?_)
    exact congrArg ULift.down ((ends 0 c.1 x).symm.trans (congrFun key.symm x))
  | succ n =>
    have key := SSet.coboundary_prismCochain (prismOf.{v', u', w, t} e c.1)
    rw [hc, SSet.prismCochain_zero, sub_zero] at key
    refine AddMonoidHom.mem_range.2
      ⟨fun x => (SSet.prismCochain (prismOf.{v', u', w, t} e c.1) x).down, funext fun x => ?_⟩
    refine Eq.trans ?_ (congrArg ULift.down ((congrFun key x).trans (ends (n + 1) c.1 x)))
    exact Eq.symm ((map_sum (AddEquiv.ulift (α := A)) (fun j : Fin (n + 2) => (-1 : ℤ) ^ (j : ℕ) •
      SSet.prismCochain (prismOf.{v', u', w, t} e c.1) ((classifyingSSet K).δ j x)) _).trans rfl)

end Homotopy

section Group

attribute [local instance] isCategoricalGroup_discrete

/-- The image of the simplex of `BG` with vertices `P`. -/
theorem Simplex.map_discreteSimplex {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [IsCategoricalGroup K] {G : Type w} [Group G] (L : MonoidalFunctor (Discrete G) K) {ι : Type}
    [Preorder ι] (P : ι → G) : map L (discreteSimplex P) = ofVertices L P := by
  have h {a b c : G} (p : a * b = c) (q : (⟨a⟩ : Discrete G) ⊗ ⟨b⟩ ⟶ ⟨c⟩) :
      μ L.toFunctor ⟨a⟩ ⟨b⟩ ≫ L.map q = compTo (functorFamily L) p := by
    subst p
    rw [compTo_rfl, Subsingleton.elim q (𝟙 _)]
    exact (congrArg _ (L.map_id _)).trans (Category.comp_id _)
  exact ext_triangle rfl fun _ _ => heq_of_eq (h (by group) _)

variable {A : Type w} [AddCommGroup A] {G H : Type (max w t)} [Group G] [Group H] (f : H →* G)
  {n : ℕ}

/-- The class of a cochain pulled back along a homomorphism of groups is the pulled back class. -/
theorem π_cocyclesMk_eq_map {z : cocycles (trivialModule.{w, t} A G) n}
    {b : (Fin n → H) → trivialModule.{w, t} A H}
    (hb : inhomogeneousCochains.d (trivialModule.{w, t} A H) n b = 0)
    (h : b = (cochainsMap f (𝟙 (trivialModule.{w, t} A H))).f n (iCocycles _ n z)) :
    π (trivialModule.{w, t} A H) n (cocyclesMk b hb) =
      groupCohomology.map f (𝟙 (trivialModule.{w, t} A H)) n
        (π (trivialModule.{w, t} A G) n z) := by
  have h₁ := ConcreteCategory.congr_hom (π_map f (𝟙 (trivialModule.{w, t} A H)) n) z
  have h₂ := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap f (𝟙 (trivialModule.{w, t} A H))) n) z
  refine Eq.trans (congrArg (π (trivialModule.{w, t} A H) n)
    ((ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance ?_)) h₁.symm
  exact (iCocycles_mk b hb).trans (h.trans h₂.symm)

/-- **Along a homomorphism of groups** the induced map is that of group cohomology. -/
theorem barClass_map (κ : classifyingCohomology (Discrete G) A n) :
    barClass.{w, t} n
        (classifyingCohomology.map { toFunctor := Discrete.monoidalFunctor f } A n κ) =
      groupCohomology.map f (𝟙 (trivialModule.{w, t} A H)) n (barClass.{w, t} n κ) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ κ
  refine π_cocyclesMk_eq_map.{w, t} f _ ?_
  rw [iCocycles_mk]
  funext v
  refine congrArg (fun x => ULift.up (c.1 x)) (simplex_discrete_ext fun i j _ => ?_)
  have hP (i : Fin (n + 1)) : f (Fin.partialProd v i) = Fin.partialProd (f ∘ v) i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i hi => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, hi]; rfl
  change f ((Fin.partialProd v i)⁻¹ * Fin.partialProd v j) =
    (Fin.partialProd (f ∘ v) i)⁻¹ * Fin.partialProd (f ∘ v) j
  rw [map_mul, map_inv, hP, hP]

variable {K : Type u} [Category.{max v u} K] [MonoidalCategory K] [IsCategoricalGroup K]

/-- **Isomorphic functors pull a class back to the same class.** -/
theorem kInvariantPullback_eq_of_iso {L L' : MonoidalFunctor (Discrete G) K} (e : L ≅ L')
    (κ : classifyingCohomology K A n) :
    kInvariantPullback.{w, v, u, t} L' κ = kInvariantPullback.{w, v, u, t} L κ :=
  congrArg (barClass n) (classifyingCohomology.map_eq_of_iso e κ)

/-- **The pullback is functorial in the group**: along a functor restricted to `H` a class pulls
back to the restriction of its pullback. -/
theorem kInvariantPullback_comp_monoidalFunctor (L : MonoidalFunctor (Discrete G) K)
    (κ : classifyingCohomology K A n) :
    kInvariantPullback.{w, v, u, t} { toFunctor := Discrete.monoidalFunctor f ⋙ L.toFunctor } κ =
      groupCohomology.map f (𝟙 (trivialModule.{w, t} A H)) n
        (kInvariantPullback.{w, v, u, t} L κ) := by
  have h := classifyingCohomology.map_comp A { toFunctor := Discrete.monoidalFunctor f } L κ
  exact (congrArg (barClass.{w, t} n) h).trans
    (barClass_map.{w, t} f (classifyingCohomology.map L A n κ))

end Group

end FurtherTheory.FourthInvariant

end
