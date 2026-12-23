import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TwistedArrow.Box
import Canon.Lemmas.InfinityCat.TwistedArrow.PairSimplices
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Extending a map on twisted arrows along a functor

Let `j : C ⟶ D` be a map, `q : E ⟶ Cᵒᵖ ⊗ D` a left fibration and `e` a map from the twisted arrows
of `C` to `E` over `Cᵒᵖ ⊗ D`.  Let `R` be a simplicial set with compatible maps to the twisted
arrows of `D` and to `Cᵒᵖ`, such as the twisted arrows of `D` with source in the image of `j`.
Over a simplex of `R` the values of `e` are given on the pairs in the first half, and the lifts
to all pairs form a trivial fibration over `R`.  A section of it, evaluated on the diagonal pairs,
is a map `R ⟶ E` over `Cᵒᵖ ⊗ D` that extends `e` up to homotopy over the base.

## Main results

* `SSet.TwistedArrow.exists_extension_along`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet.TwistedArrow

open SimplexCategory

variable {C D E R : SSet.{u}}

/-- The map of pairs to `Cᵒᵖ ⊗ D` given by a simplex of `Cᵒᵖ` and a doubled simplex of `D`. -/
def pairsBase {n : ℕ} (c : C.op.obj (op ⦋n⦌)) (σ : D.obj (op (edgewise.obj ⦋n⦌))) :
    (pairs.{u} n : SSet.{u}) ⟶ C.op ⊗ D :=
  (pairs n).ι ≫ (yonedaEquiv.symm c ⊗ₘ
    (yonedaEquiv (X := D) (n := ⦋(edgewise.obj ⦋n⦌).len⦌)).symm σ)

/-- The values on the first half of a map out of the twisted arrows of `C`. -/
def lowMap (e : edgewiseSubdivision.obj C ⟶ E) {n : ℕ} (c : C.op.obj (op ⦋n⦌)) :
    (lowPairs.{u} n : SSet.{u}) ⟶ E where
  app d := ↾fun z => e.app d (C.map (lowChain z).op (opObjEquiv c))
  naturality d d' f := by
    ext z
    change e.app d' (C.map (lowChain _).op _) = E.map f (e.app d (C.map (lowChain z).op _))
    refine Eq.trans (congrArg (e.app d') ?_) (NatTrans.naturality_apply e f _)
    refine Eq.trans ?_ (map_comp_op C _ _ _)
    refine congrArg (fun g => C.map (Quiver.Hom.op g) _) (eq_lowChain _ ?_).symm
    rw [Category.assoc, lowChain_comp]
    exact (chain_map f ⟨z.1, z.2.1⟩).symm

/-- The inclusion of the first half. -/
abbrev lowInclusion (n : ℕ) : (lowPairs.{u} n : SSet.{u}) ⟶ pairs n :=
  Subcomplex.homOfLE lowPairs_le

/-- The first half is preserved. -/
lemma mem_lowPairs_pairsMap {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) {d : SimplexCategoryᵒᵖ}
    (a : (pairs.{u} m : SSet.{u}).obj d) :
    ((pairsMap θ).app d a).1 ∈ (lowPairs k).obj d ↔ a.1 ∈ (lowPairs m).obj d := by
  refine ⟨fun h => ⟨a.2, fun i => ?_⟩, fun h => ⟨((pairsMap θ).app d a).2, fun i => ?_⟩⟩
  · refine le_of_not_gt fun hlt => (h.2 i).not_gt ?_
    rcases exists_copy (m := ⦋m⦌) (stdSimplex.asOrderHom a.1.2 i) with ⟨b, hb⟩ | ⟨b, hb⟩
    · rw [← hb] at hlt
      exact absurd (leftCopy_lt_leftCopy.1 hlt) (Fin.not_lt_zero _)
    · change leftCopy (m := ⦋k⦌) 0 < (edgewise.map θ).toOrderHom (stdSimplex.asOrderHom a.1.2 i)
      rw [← hb, edgewise_map_rightCopy]
      exact leftCopy_lt_rightCopy _ _
  · have h' := (edgewise.map θ).toOrderHom.monotone (h.2 i)
    rw [edgewise_map_leftCopy] at h'
    exact h'.trans (le_of_not_gt fun hlt => Fin.not_lt_zero _ (leftCopy_lt_leftCopy.1 hlt))

/-- The map of first halves of a map of simplices. -/
def lowPairsMap {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) : (lowPairs.{u} m : SSet.{u}) ⟶ lowPairs k where
  app d := ↾fun z => ⟨((pairsMap θ).app d ⟨z.1, z.2.1⟩).1,
    (mem_lowPairs_pairsMap θ ⟨z.1, z.2.1⟩).2 z.2⟩
  naturality _ _ _ := rfl

/-- The chain of the image of a simplex in the first half. -/
lemma lowChain_lowPairsMap {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) {d : SimplexCategoryᵒᵖ}
    (z : (lowPairs.{u} m : SSet.{u}).obj d) :
    lowChain ((lowPairsMap θ).app d z) = lowChain z ≫ rev.map θ := by
  refine (eq_lowChain _ ?_).symm
  exact (((Category.assoc _ _ _).trans
      (congrArg (lowChain z ≫ ·) (inl'_comp_edgewise_map θ).symm)).trans
    (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ edgewise.map θ) (lowChain_comp z)).trans
        (chain_pairsMap θ ⟨z.1, z.2.1⟩).symm)

/-- Restriction of the base of pairs. -/
lemma pairsMap_comp_pairsBase {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌) (c : C.op.obj (op ⦋k⦌))
    (σ : D.obj (op (edgewise.obj ⦋k⦌))) :
    pairsMap θ ≫ pairsBase c σ =
      pairsBase (C.op.map θ.op c) (D.map (edgewise.map θ).op σ) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext ?_ ?_
  · exact Functor.map_comp_apply C.op θ.op (stdSimplex.objEquiv z.1.1).op c
  · exact Functor.map_comp_apply D (edgewise.map θ).op
      (show d.unop ⟶ edgewise.obj ⦋m⦌ from stdSimplex.objEquiv z.1.2).op σ

/-- Restriction of the values on the first half. -/
lemma lowPairsMap_comp_lowMap (e : edgewiseSubdivision.obj C ⟶ E) {m k : ℕ} (θ : ⦋m⦌ ⟶ ⦋k⦌)
    (c : C.op.obj (op ⦋k⦌)) :
    lowPairsMap θ ≫ lowMap e c = lowMap e (C.op.map θ.op c) := by
  ext d z
  change e.app d (C.map (lowChain ((lowPairsMap θ).app d z)).op _) = _
  rw [lowChain_lowPairsMap, op_comp, Functor.map_comp_apply]
  rfl

/-- The pairs on the faces. -/
def facePairs (n : ℕ) : (PairSpace.{u} n).Subcomplex where
  obj d := {z | z ∈ (pairs n).obj d ∧ ∃ k, IsOn (Finset.univ.erase k) z}
  map f _ hz := ⟨(pairs n).map f hz.1, hz.2.imp fun _ hk _ => hk _⟩

/-- A set of vertices containing the support of a simplex of pairs is the image of a monomorphism
from whose pairs the simplex comes. -/
lemma exists_support {n : ℕ} {d : SimplexCategoryᵒᵖ} (z : (pairs.{u} n : SSet.{u}).obj d)
    (S : Finset (Fin (n + 1))) (hz : IsOn S z.1) :
    ∃ (l : ℕ) (ι : ⦋l⦌ ⟶ ⦋n⦌), StrictMono ι.toOrderHom ∧ (∀ i, ι.toOrderHom i ∈ S) ∧
      (∀ c ∈ S, ∃ i, ι.toOrderHom i = c) ∧ ∃ b, (pairsMap ι).app d b = z := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (hz 0).1)
  let ι : ⦋l⦌ ⟶ ⦋n⦌ := Hom.mk (S.orderEmbOfFin hl).toOrderHom
  have hι : StrictMono ι.toOrderHom := (S.orderEmbOfFin hl).strictMono
  have hS : ∀ c ∈ S, ∃ i, ι.toOrderHom i = c := fun c hc =>
    (show c ∈ Set.range (S.orderEmbOfFin hl) from (S.range_orderEmbOfFin hl).symm ▸ hc)
  exact ⟨l, ι, hι, S.orderEmbOfFin_mem hl, hS, exists_pairsMap_eq ι hι z hz hS⟩

/-- A simplex of pairs on a face comes from a proper face. -/
lemma exists_face_of_mem {n : ℕ} {d : SimplexCategoryᵒᵖ}
    {z : (facePairs.{u} n : SSet.{u}).obj d} :
    ∃ (m : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌), (∃ a, a ∉ Set.range θ.toOrderHom) ∧
      StrictMono θ.toOrderHom ∧ ∃ a, (pairsMap θ).app d a = ⟨z.1, z.2.1⟩ := by
  obtain ⟨k, hk⟩ := z.2.2
  obtain ⟨l, ι, hι, hS, -, hb⟩ := exists_support ⟨z.1, z.2.1⟩ _ hk
  exact ⟨l, ι, ⟨k, fun ⟨c, hc⟩ => Finset.notMem_erase k _ (hc ▸ hS c)⟩, hι, hb⟩

section

variable {n : ℕ} {ℓ : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), (∃ a, a ∉ Set.range θ.toOrderHom) →
    ((pairs.{u} m : SSet.{u}) ⟶ E)}
  (hℓ : ∀ {l m : ℕ} (u' : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : ∃ a, a ∉ Set.range θ.toOrderHom)
    (h' : ∃ a, a ∉ Set.range (u' ≫ θ).toOrderHom), ℓ (u' ≫ θ) h' = pairsMap u' ≫ ℓ θ h)

include hℓ

/-- A compatible family on the proper faces does not depend on a monomorphic presentation. -/
lemma app_eq_of_pairsMap_eq {d : SimplexCategoryᵒᵖ} {m m' : ℕ} {θ : ⦋m⦌ ⟶ ⦋n⦌}
    {θ' : ⦋m'⦌ ⟶ ⦋n⦌} (h : ∃ a, a ∉ Set.range θ.toOrderHom)
    (h' : ∃ a, a ∉ Set.range θ'.toOrderHom) (hθ' : StrictMono θ'.toOrderHom)
    (hθ : StrictMono θ.toOrderHom) {a : (pairs.{u} m : SSet.{u}).obj d}
    {a' : (pairs.{u} m' : SSet.{u}).obj d} (e : (pairsMap θ).app d a = (pairsMap θ').app d a') :
    (ℓ θ h).app d a = (ℓ θ' h').app d a' := by
  classical
  have k₁ := isOn_pairsMap θ a (S := Finset.univ.filter fun b => ∃ c, θ.toOrderHom c = b)
    fun c => Finset.mem_filter.2 ⟨Finset.mem_univ _, c, rfl⟩
  have k₂ := isOn_pairsMap θ' a' (S := Finset.univ.filter fun b => ∃ c, θ'.toOrderHom c = b)
    fun c => Finset.mem_filter.2 ⟨Finset.mem_univ _, c, rfl⟩
  rw [← e] at k₂
  obtain ⟨l, ι, -, hι, -, b, hb⟩ := exists_support _ _ (isOn_inter.2 ⟨k₁, k₂⟩)
  obtain ⟨u₁, hu₁⟩ := exists_comp_eq_of_forall_mem_range θ hθ ι fun i =>
    (Finset.mem_filter.1 (Finset.mem_inter.1 (hι i)).1).2
  obtain ⟨u₂, hu₂⟩ := exists_comp_eq_of_forall_mem_range θ' hθ' ι fun i =>
    (Finset.mem_filter.1 (Finset.mem_inter.1 (hι i)).2).2
  subst hu₁
  have hι' : ∃ c, c ∉ Set.range (u₁ ≫ θ).toOrderHom :=
    h.imp fun c hc ⟨i, hi⟩ => hc ⟨u₁.toOrderHom i, hi⟩
  obtain rfl : (pairsMap u₁).app d b = a := pairsMap_injective hθ
    ((congrArg (fun g : (pairs.{u} l : SSet.{u}) ⟶ pairs n => g.app d b)
      (pairsMap_comp u₁ θ)).symm.trans hb)
  obtain rfl : (pairsMap u₂).app d b = a' := pairsMap_injective hθ'
    (((congrArg (fun g : (pairs.{u} l : SSet.{u}) ⟶ pairs n => g.app d b)
      (pairsMap_comp u₂ θ')).symm.trans
        ((congrArg (fun g => (pairsMap g).app d b) hu₂).trans hb)).trans e)
  have e₁ := hℓ u₁ θ h hι'
  have e₂ : ℓ (u₁ ≫ θ) hι' = pairsMap u₂ ≫ ℓ θ' h' := by
    have := hℓ u₂ θ' h' (hu₂.symm ▸ hι')
    simp only [hu₂] at this
    exact this
  exact congrArg (fun g : (pairs.{u} l : SSet.{u}) ⟶ E => g.app d b) (e₁.symm.trans e₂)

/-- A compatible family on the proper faces is a map on the pairs on the faces. -/
theorem exists_map_facePairs :
    ∃ F : (facePairs.{u} n : SSet.{u}) ⟶ E, ∀ {d : SimplexCategoryᵒᵖ} {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
      (h : ∃ a, a ∉ Set.range θ.toOrderHom) (a : (pairs.{u} m : SSet.{u}).obj d)
      (z : (facePairs.{u} n : SSet.{u}).obj d), ((pairsMap θ).app d a).1 = z.1 →
      F.app d z = (ℓ θ h).app d a := by
  classical
  have key : ∀ {d : SimplexCategoryᵒᵖ} (z : (facePairs.{u} n : SSet.{u}).obj d), ∃ v : E.obj d,
      ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : ∃ a, a ∉ Set.range θ.toOrderHom)
        (a : (pairs.{u} m : SSet.{u}).obj d),
        ((pairsMap θ).app d a).1 = z.1 → (ℓ θ h).app d a = v := fun {d} z => by
    obtain ⟨m', θ', h', hθ', a', ha'⟩ := exists_face_of_mem (z := z)
    refine ⟨(ℓ θ' h').app d a', fun {m} θ h a hz => ?_⟩
    -- factor `θ` through its image
    obtain ⟨l, ι, hι, hιS, hSι, -⟩ := exists_support ((pairsMap θ).app d a)
      (Finset.univ.filter fun b => ∃ c, θ.toOrderHom c = b) (isOn_pairsMap θ a fun c =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, c, rfl⟩)
    obtain ⟨p, hp⟩ := exists_comp_eq_of_forall_mem_range ι hι θ fun i =>
      hSι _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, rfl⟩)
    subst hp
    have hι' : ∃ c, c ∉ Set.range ι.toOrderHom := h.imp fun c hc ⟨i, hi⟩ => by
      obtain ⟨s, hs⟩ := (Finset.mem_filter.1 (hιS i)).2
      exact hc ⟨s, hs.trans hi⟩
    rw [hℓ p ι hι' h]
    refine app_eq_of_pairsMap_eq hℓ hι' h' hθ' hι ?_
    exact ((congrArg (fun g : (pairs.{u} m : SSet.{u}) ⟶ pairs n => g.app d a)
      (pairsMap_comp p ι)).symm.trans (Subtype.ext hz)).trans ha'.symm
  choose val hval using @key
  let F : (facePairs.{u} n : SSet.{u}) ⟶ E :=
    { app := fun d => ↾fun z => val z
      naturality := fun d d' f => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        obtain ⟨m, θ, h, -, a, ha⟩ := exists_face_of_mem (z := z)
        have ha₁ : ((pairsMap θ).app d a).1 = z.1 :=
          congrArg (fun v : (pairs.{u} n : SSet.{u}).obj d => v.1) ha
        change val ((facePairs n : SSet.{u}).map f z) = E.map f (val z)
        rw [← hval z θ h a ha₁, ← hval ((facePairs n : SSet.{u}).map f z) θ h
          ((pairs m : SSet.{u}).map f a) (congrArg ((PairSpace n).map f) ha₁)]
        exact NatTrans.naturality_apply (ℓ θ h) f a }
  exact ⟨F, fun θ h a z hz => (hval z θ h a hz).symm⟩

end

section

variable (q : E ⟶ C.op ⊗ D) (e : edgewiseSubdivision.obj C ⟶ E)
  (r : R ⟶ edgewiseSubdivision.obj D) (cl : R ⟶ C.op)

/-- A lift to all pairs over a simplex of `R` that extends the values on the first half. -/
def IsPairsLift {d : SimplexCategoryᵒᵖ} (x : R.obj d)
    (ℓ : (pairs.{u} d.unop.len : SSet.{u}) ⟶ E) : Prop :=
  ℓ ≫ q = pairsBase (cl.app d x) (r.app d x) ∧ lowInclusion _ ≫ ℓ = lowMap e (cl.app d x)

variable {q e r cl} in
/-- Lifts to all pairs restrict. -/
lemma IsPairsLift.map {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') {x : R.obj d}
    {ℓ : (pairs.{u} d.unop.len : SSet.{u}) ⟶ E} (h : IsPairsLift q e r cl x ℓ) :
    IsPairsLift q e r cl (R.map f x) (pairsMap f.unop ≫ ℓ) := by
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, h.1, NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact pairsMap_comp_pairsBase _ _ _
  · rw [NatTrans.naturality_apply, show lowInclusion _ ≫ pairsMap f.unop ≫ ℓ =
      lowPairsMap f.unop ≫ lowInclusion _ ≫ ℓ from rfl, h.2]
    exact lowPairsMap_comp_lowMap e _ _

/-- The simplicial set of lifts to all pairs. -/
def pairsLifts : SSet.{u} where
  obj d := {w : R.obj d × ((pairs.{u} d.unop.len : SSet.{u}) ⟶ E) //
    IsPairsLift q e r cl w.1 w.2}
  map f := ↾fun w => ⟨(R.map f w.1.1, pairsMap f.unop ≫ w.1.2), w.2.map f⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext (Prod.ext ?_ ?_)
    · exact Functor.map_id_apply R d w.1.1
    · exact (congrArg (· ≫ w.1.2) (pairsMap_id _)).trans (Category.id_comp _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext (Prod.ext ?_ ?_)
    · exact Functor.map_comp_apply R f g w.1.1
    · exact (congrArg (· ≫ w.1.2) (pairsMap_comp g.unop f.unop)).trans (Category.assoc _ _ _)

/-- The simplex of `R` under a lift. -/
def pairsLifts.proj : pairsLifts q e r cl ⟶ R where
  app _ := ↾fun w => w.1.1

/-- The value of a lift on the diagonal pairs. -/
def pairsLifts.eval : pairsLifts q e r cl ⟶ E where
  app d := ↾fun w => w.1.2.app d (diagonalPair d.unop.len)
  naturality d d' f := by
    ext w
    exact (congrArg (w.1.2.app d') (pairsMap_diagonalPair f.unop)).trans
      (NatTrans.naturality_apply w.1.2 f (diagonalPair d.unop.len))

/-- The lifts lie over the projections of the simplices of `R`. -/
lemma pairsLifts.eval_comp :
    pairsLifts.eval q e r cl ≫ q =
      pairsLifts.proj q e r cl ≫ lift cl (r ≫ D.twistedDiagonal ≫ snd _ _) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_
  refine (congrArg (fun g : (pairs.{u} d.unop.len : SSet.{u}) ⟶ C.op ⊗ D =>
    g.app d (diagonalPair d.unop.len)) w.2.1).trans (Prod.ext ?_ rfl)
  exact Functor.map_id_apply C.op d (cl.app d w.1.1)

variable {q e r cl}

/-- The values on the first half lie over the base. -/
lemma lowMap_comp {j : C ⟶ D}
    (he : e ≫ q = C.twistedDiagonal ≫ (C.op ◁ j))
    (hr : r ≫ D.twistedDiagonal ≫ fst _ _ = cl ≫ opFunctor.map j)
    {d : SimplexCategoryᵒᵖ} (x : R.obj d) :
    lowMap e (cl.app d x) ≫ q =
      lowInclusion d.unop.len ≫ pairsBase (cl.app d x) (r.app d x) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine (congrArg (fun g : edgewiseSubdivision.obj C ⟶ C.op ⊗ D =>
    g.app k (C.map (lowChain z).op (opObjEquiv (cl.app d x)))) he).trans ?_
  have h₁ : AugmentedSimplexCategory.inl' (rev.obj k.unop) k.unop ≫ lowChain z =
      rev.map (stdSimplex.objEquiv z.1.1) := by
    refine comp_injective _ strictMono_inl' ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lowChain_comp z)).trans
      (inl'_comp_chain ⟨z.1, z.2.1⟩))
  have h₂ : (show k.unop ⟶ edgewise.obj ⦋d.unop.len⦌ from stdSimplex.objEquiv z.1.2) =
      (AugmentedSimplexCategory.inr' k.unop k.unop ≫ lowChain z) ≫
        AugmentedSimplexCategory.inl' (rev.obj ⦋d.unop.len⦌) ⦋d.unop.len⦌ :=
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lowChain_comp z)).trans
      (inr'_comp_chain ⟨z.1, z.2.1⟩))).symm
  have hσ : j.app _ (opObjEquiv (cl.app d x)) =
      D.map (AugmentedSimplexCategory.inl' (rev.obj ⦋d.unop.len⦌) ⦋d.unop.len⦌).op (r.app d x) :=
    (congrArg (fun g : R ⟶ D.op => g.app d x) hr).symm
  refine Prod.ext ?_ ?_
  · exact (map_comp_op C _ _ _).symm.trans
      (congrArg (fun g => C.map (Quiver.Hom.op g) (opObjEquiv (cl.app d x))) h₁)
  · change j.app k (C.map (AugmentedSimplexCategory.inr' k.unop k.unop).op
        (C.map (lowChain z).op (opObjEquiv (cl.app d x)))) =
      D.map (show k.unop ⟶ edgewise.obj ⦋d.unop.len⦌ from stdSimplex.objEquiv z.1.2).op (r.app d x)
    exact (congrArg (j.app k) (map_comp_op C _ _ _).symm).trans
      (((NatTrans.naturality_apply j (AugmentedSimplexCategory.inr' k.unop k.unop ≫ lowChain z).op
        (opObjEquiv (cl.app d x))).trans (congrArg (D.map _) hσ)).trans
          ((map_comp_op D _ _ _).symm.trans
            (congrArg (fun g => D.map (Quiver.Hom.op g) (r.app d x)) h₂.symm)))

/-- The lifts to all pairs form a trivial fibration over `R`. -/
theorem rlp_pairsLifts_proj (hq : leftFibrations q) {j : C ⟶ D}
    (he : e ≫ q = C.twistedDiagonal ≫ (C.op ◁ j))
    (hr : r ≫ D.twistedDiagonal ≫ fst _ _ = cl ≫ opFunctor.map j) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pairsLifts.proj q e r cl) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {top bot} sq => ?_⟩
  let x : R.obj (op ⦋n⦌) := yonedaEquiv bot
  have mem : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), (∃ a, a ∉ Set.range θ.toOrderHom) →
      stdSimplex.objEquiv.symm θ ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) :=
    fun {m} θ h => (mem_boundary_iff_notMem_range (d := m) _).2 h
  let w : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), (∃ a, a ∉ Set.range θ.toOrderHom) →
      (pairsLifts q e r cl).obj (op ⦋m⦌) := fun θ h => top.app _ ⟨_, mem θ h⟩
  have hw₁ : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : ∃ a, a ∉ Set.range θ.toOrderHom),
      (w θ h).1.1 = R.map θ.op x := fun {m} θ h =>
    (congrArg (fun g : (∂Δ[n] : SSet.{u}) ⟶ R => g.app _ ⟨_, mem θ h⟩) sq.w).trans
      ((congrArg (fun g => bot.app _ (stdSimplex.objEquiv.symm g)) (Category.comp_id θ).symm).trans
        (NatTrans.naturality_apply bot θ.op (stdSimplex.objEquiv.symm (𝟙 _))))
  obtain ⟨F, hF⟩ := exists_map_facePairs (ℓ := fun {m} θ h => (w (m := m) θ h).1.2) fun {l m} u' θ h h' =>
    congrArg (fun v : (pairsLifts q e r cl).obj (op ⦋l⦌) => v.1.2)
      (NatTrans.naturality_apply top u'.op ⟨_, mem θ h⟩)
  obtain ⟨G, hG₁, hG₂⟩ := InfinityCat.exists_glue (lowPairs n) (facePairs n) (boundaryPairs n)
    (fun d z hz => hz.2.elim (fun h => Or.inl ⟨hz.1, h.1⟩) fun h => Or.inr ⟨hz.1, h⟩)
    (lowMap e (cl.app (op ⦋n⦌) x)) F (fun d z hA hB => by
      obtain ⟨m, θ, h, -, a, ha⟩ := exists_face_of_mem (z := ⟨z, hB⟩)
      have ha₁ : ((pairsMap θ).app d a).1 = z :=
        congrArg (fun v : (pairs.{u} n : SSet.{u}).obj d => v.1) ha
      let a' : (lowPairs.{u} m : SSet.{u}).obj d :=
        ⟨a.1, (mem_lowPairs_pairsMap θ a).1 (ha₁.symm ▸ hA)⟩
      have hza : (lowPairsMap θ).app d a' = ⟨z, hA⟩ := Subtype.ext ha₁
      rw [hF θ h a ⟨z, hB⟩ ha₁]
      refine Eq.trans ?_ (congrArg (fun g => g.app d a') (w θ h).2.2).symm
      rw [hw₁ θ h, NatTrans.naturality_apply, ← lowPairsMap_comp_lowMap]
      exact (congrArg ((lowMap e (cl.app (op ⦋n⦌) x)).app d) hza).symm)
  have hl := leftAnodyne_homOfLE_pairs.{u} n q hq
  have sqG : CommSq G (Subcomplex.homOfLE boundaryPairs_le) q
      (pairsBase (cl.app (op ⦋n⦌) x) (r.app (op ⦋n⦌) x)) := ⟨by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun zz => ?_
    obtain ⟨z, hz⟩ := zz
    rcases hz.2 with h | h
    · refine (congrArg (q.app d) (hG₁ d z hz ⟨hz.1, h.1⟩)).trans ?_
      exact congrArg (fun g : (lowPairs.{u} n : SSet.{u}) ⟶ C.op ⊗ D =>
        g.app d ⟨z, hz.1, h.1⟩) (lowMap_comp he hr x)
    · obtain ⟨m, θ, hθ, -, a, ha⟩ := exists_face_of_mem (z := ⟨z, hz.1, h⟩)
      refine (congrArg (q.app d) ((hG₂ d z hz ⟨hz.1, h⟩).trans
        (hF θ hθ a _ (congrArg (fun v : (pairs.{u} n : SSet.{u}).obj d => v.1) ha)))).trans ?_
      refine (congrArg (fun g : (pairs.{u} m : SSet.{u}) ⟶ C.op ⊗ D => g.app d a)
        (w θ hθ).2.1).trans ?_
      rw [hw₁ θ hθ, NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact ((congrArg (fun g => g.app d a)
        (pairsMap_comp_pairsBase θ (cl.app (op ⦋n⦌) x) (r.app (op ⦋n⦌) x)).symm)).trans
          (congrArg ((pairsBase (cl.app (op ⦋n⦌) x) (r.app (op ⦋n⦌) x)).app d) ha)⟩
  have hlift : IsPairsLift q e r cl x sqG.lift := by
    refine ⟨sqG.fac_right, ?_⟩
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun zz => ?_
    obtain ⟨z, hz⟩ := zz
    have hb : z ∈ (boundaryPairs n).obj d :=
      ⟨hz.1, Or.inl ⟨hz.2, fun _ => ⟨Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩⟩⟩
    exact (congrArg (fun g => g.app d ⟨z, hb⟩) sqG.fac_left).trans (hG₁ d z hb hz)
  let v : (pairsLifts q e r cl).obj (op ⦋n⦌) := ⟨(x, sqG.lift), hlift⟩
  refine ⟨⟨⟨yonedaEquiv.symm v, ?_, yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
    (congrArg (fun t => (pairsLifts.proj q e r cl).app _ t)
      (Equiv.apply_symm_apply yonedaEquiv v)))⟩⟩⟩
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun tt => ?_
  obtain ⟨m, rfl⟩ : ∃ m, d = op ⦋m⦌ := ⟨d.unop.len, rfl⟩
  obtain ⟨t, ht⟩ := tt
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range (d := m) _).1 ht
  refine Subtype.ext (Prod.ext (hw₁ θ ⟨k, hk⟩).symm ?_)
  change pairsMap θ ≫ sqG.lift = (w θ ⟨k, hk⟩).1.2
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  let z := (pairsMap θ).app d a
  have hzk : IsOn (Finset.univ.erase k) z.1 := isOn_pairsMap θ a fun c =>
    Finset.mem_erase.2 ⟨fun hc => hk ⟨c, hc⟩, Finset.mem_univ _⟩
  have hb : z.1 ∈ (boundaryPairs n).obj d := ⟨z.2, Or.inr ⟨k, hzk⟩⟩
  exact ((congrArg (fun g => g.app d ⟨z.1, hb⟩) sqG.fac_left).trans
    (hG₂ d z.1 hb ⟨z.2, k, hzk⟩)).trans (hF θ ⟨k, hk⟩ a ⟨z.1, z.2, k, hzk⟩ rfl)

end

/-- A map on the twisted arrows of `C` over `Cᵒᵖ ⊗ D` extends, up to homotopy over the base, to
every simplicial set over the twisted arrows of `D` with source in the image of `j`. -/
theorem exists_extension_along {j : C ⟶ D} {q : E ⟶ C.op ⊗ D} (hq : leftFibrations q)
    (e : edgewiseSubdivision.obj C ⟶ E) (he : e ≫ q = C.twistedDiagonal ≫ (C.op ◁ j))
    (r : R ⟶ edgewiseSubdivision.obj D) (cl : R ⟶ C.op)
    (hr : r ≫ D.twistedDiagonal ≫ fst _ _ = cl ≫ opFunctor.map j)
    (g : edgewiseSubdivision.obj C ⟶ R) (hg : g ≫ r = edgewiseSubdivision.map j)
    (hg' : g ≫ cl = C.twistedDiagonal ≫ fst _ _) :
    ∃ φ : R ⟶ E, φ ≫ q = lift cl (r ≫ D.twistedDiagonal ≫ snd _ _) ∧
      ∃ H : edgewiseSubdivision.obj C ⊗ Δ[1] ⟶ E, ι₀ ≫ H = g ≫ φ ∧ ι₁ ≫ H = e ∧
        H ≫ q = fst _ _ ≫ e ≫ q := by
  have hW := rlp_pairsLifts_proj (q := q) (e := e) (r := r) (cl := cl) hq he hr
  obtain ⟨s, -, hs, -⟩ := InfinityCat.exists_section_homotopy_over (pairsLifts.proj q e r cl)
    fun _ => hW _ (MorphismProperty.monomorphisms.infer_property _)
  -- the lift that the twisted arrows of `C` carry themselves
  let full : ∀ {d : SimplexCategoryᵒᵖ}, (edgewiseSubdivision.obj C).obj d →
      ((pairs.{u} d.unop.len : SSet.{u}) ⟶ edgewiseSubdivision.obj C) := fun {d} τ =>
    { app := fun k => ↾fun z => C.map (chain z).op τ
      naturality := fun k k' f => by
        ext z
        exact (congrArg (fun h => C.map (Quiver.Hom.op h) τ) (chain_map f z)).trans
          (map_comp_op C _ _ τ) }
  have hfull : ∀ {d : SimplexCategoryᵒᵖ} (τ : (edgewiseSubdivision.obj C).obj d),
      IsPairsLift q e r cl (g.app d τ) (full τ ≫ e) := fun {d} τ => by
    have hτ : r.app d (g.app d τ) = (edgewiseSubdivision.map j).app d τ :=
      congrArg (fun φ : edgewiseSubdivision.obj C ⟶ edgewiseSubdivision.obj D => φ.app d τ) hg
    have hc : cl.app d (g.app d τ) = (C.twistedDiagonal ≫ fst _ _).app d τ :=
      congrArg (fun φ : edgewiseSubdivision.obj C ⟶ C.op => φ.app d τ) hg'
    rw [IsPairsLift, hτ, hc]
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, he]
      refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
      refine Prod.ext ?_ ?_
      · exact (map_comp_op C _ _ τ).symm.trans ((congrArg
          (fun h => C.map (Quiver.Hom.op h) τ) (inl'_comp_chain z)).trans (map_comp_op C _ _ τ))
      · change j.app k (C.map (AugmentedSimplexCategory.inr' k.unop k.unop).op
            (C.map (chain z).op τ)) = D.map _ (j.app _ τ)
        exact (congrArg (j.app k) ((map_comp_op C _ _ τ).symm.trans
          (congrArg (fun h => C.map (Quiver.Hom.op h) τ) (inr'_comp_chain z)))).trans
            (NatTrans.naturality_apply j _ τ)
    · ext k z
      refine congrArg (e.app k) ?_
      exact ((congrArg (fun h => C.map (Quiver.Hom.op h) τ) (lowChain_comp z)).symm.trans
        (map_comp_op C _ _ τ))
  let s' : edgewiseSubdivision.obj C ⟶ pairsLifts q e r cl :=
    { app := fun d => ↾fun τ => ⟨(g.app d τ, full τ ≫ e), hfull τ⟩
      naturality := fun d d' f => by
        refine ConcreteCategory.hom_ext _ _ fun τ => Subtype.ext (Prod.ext ?_ ?_)
        · exact NatTrans.naturality_apply g f τ
        · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => congrArg (e.app k) ?_
          exact ((congrArg (fun h => C.map (Quiver.Hom.op h) τ) (chain_pairsMap f.unop z)).trans
            (map_comp_op C _ _ τ)).symm }
  have hs' : (g ≫ s) ≫ pairsLifts.proj q e r cl = s' ≫ pairsLifts.proj q e r cl := by
    rw [Category.assoc, hs, Category.comp_id]
    rfl
  obtain ⟨G, hG₀, hG₁, hG, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hW
    (⊥ : (edgewiseSubdivision.obj C).Subcomplex).ι (g ≫ s) s'
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim) hs'
  have heval : s' ≫ pairsLifts.eval q e r cl = e := by
    ext d τ
    refine congrArg (e.app d) ?_
    change C.map (chain (diagonalPair d.unop.len)).op τ = τ
    rw [chain_diagonalPair, op_id]
    exact Functor.map_id_apply C _ τ
  refine ⟨s ≫ pairsLifts.eval q e r cl, by rw [Category.assoc, pairsLifts.eval_comp,
    reassoc_of% hs], G ≫ pairsLifts.eval q e r cl, by rw [reassoc_of% hG₀],
    by rw [reassoc_of% hG₁, heval], ?_⟩
  rw [Category.assoc, pairsLifts.eval_comp, reassoc_of% hG, reassoc_of% hs,
    ← heval, Category.assoc, pairsLifts.eval_comp]
  rfl

end SSet.TwistedArrow
