import Canon.Lemmas.InfinityCat.BMInert
import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# Disjoint copies of `BM^⊗`

The product of `BM^⊗` with two points that no edge joins. A copy of an inert edge is inert over
pointed sets, every edge stays in its copy, and `Pr(-, X)` sends inert edges to inert edges.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet.DisjointCopies

/-- A constant map takes its value at every vertex. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- Two points with no edge between them. -/
abbrev apartPts : SSet.{u} := nerve (Discrete (ULift.{u} Bool))

/-- The vertex of a point. -/
abbrev apart (b : Bool) : apartPts.{u} _⦋0⦌ := ComposableArrows.mk₀ ⟨⟨b⟩⟩

/-- Two disjoint copies of `BM^⊗`. -/
abbrev copiesQ : bmNerve.{u} ⊗ apartPts.{u} ⟶ bmNerve.{u} := fst _ _

/-- An edge joins a point to itself only. -/
theorem apart_edge (e : apartPts.{u} _⦋1⦌) : apartPts.δ 1 e = apartPts.δ 0 e :=
  ComposableArrows.ext₀ (Discrete.ext (Discrete.eq_of_hom (e.map' 0 1 (by decide) le_rfl)))

/-- A map to the two points takes one value at both ends of an edge. -/
theorem apart_map_edge {X : SSet.{u}} (φ : X ⟶ apartPts.{u}) (e : X _⦋1⦌) :
    φ.app _ (X.δ 1 e) = φ.app _ (X.δ 0 e) :=
  ((SSet.δ_naturality_apply φ 1 e).trans (apart_edge _)).trans (SSet.δ_naturality_apply φ 0 e).symm

/-- Maps to the two points that agree on vertices are equal. -/
theorem hom_ext_apartPts {X : SSet.{u}} {f g : X ⟶ apartPts.{u}}
    (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  ext n x
  induction n using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  have key (φ : X ⟶ apartPts.{u}) (k : Fin (n + 1)) : (φ.app _ x).obj k =
      (φ.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op x)).obj 0 := by
    rw [NatTrans.naturality_apply]
    rfl
  rename_i k
  exact congrArg (fun c => c.as.down)
    ((key f k).trans ((congrArg (fun s => s.obj 0) (h _)).trans (key g k).symm))

/-- Every copy of an inert edge of `BM^⊗` is inert. -/
theorem isInertOver_copy (b : Bool) (e : bmNerve.{u} _⦋1⦌) (he : IsInertOver bmProj e) :
    IsInertOver (copiesQ ≫ bmProj) ((lift (𝟙 _) (const (apart b))).app _ e) := by
  refine ⟨he.1, fun n σ τ hσ sq => ?_⟩
  obtain ⟨⟨l⟩⟩ := he.2 n (σ ≫ fst _ _) τ
    (congrArg (fun t => (fst bmNerve.{u} apartPts.{u}).app _ t) hσ)
    ⟨by simpa only [Category.assoc] using sq.w⟩
  have hzero : (σ ≫ snd _ _).app _ (horn.const n 0 0 (op ⦋0⦌)) = apart b := by
    refine (congrArg (fun t => (σ ≫ snd _ _).app _ t) ?_).trans
      ((SSet.δ_naturality_apply (σ ≫ snd _ _) 1 (horn.edge (n + 2) 0 0 1 (Fin.zero_le _)
        (by rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]; exact Finset.card_le_two.trans (by omega)))).trans
      ((congrArg (fun t => apartPts.δ 1 ((snd bmNerve.{u} apartPts.{u}).app _ t)) hσ).trans ?_))
    · exact Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
    · exact ((SSet.δ_naturality_apply (const (apart b)) 1 e)).symm.trans (const_app_zero _ _)
  have hsnd : σ ≫ snd _ _ = const (apart b) := hom_ext_apartPts fun x => by
    obtain ⟨k, rfl⟩ : ∃ k, horn.const n 0 k (op ⦋0⦌) = x :=
      ⟨stdSimplex.obj₀Equiv x.1, Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply x.1)⟩
    refine Eq.trans ?_ (hzero.trans (const_app_zero _ _).symm)
    refine Eq.trans ?_ ((apart_map_edge (σ ≫ snd _ _) (horn.edge (n + 2) 0 0 k (Fin.zero_le k)
      (by rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]; exact Finset.card_le_two.trans (by omega)))).symm.trans ?_) <;>
      exact congrArg (fun t => (σ ≫ snd _ _).app _ t)
        (Subtype.ext (stdSimplex.ext _ _ fun j => by fin_cases j; rfl))
  refine ⟨⟨{ l := lift l.l (const (apart b)), fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst]
      exact l.fac_left
    · rw [Category.assoc, lift_snd, comp_const, hsnd]
  · rw [lift_fst_assoc]
    exact l.fac_right

/-- The map `x → (⟨0⟩, ∅)` of `LM^⊗`. -/
def dropLetters (x : LM) : x ⟶ Ass.toLM.obj (show Assoc from (0 : ℕ)) :=
  ⟨⟨FinPointed.ofPartial fun _ => none, Fin.elim0, fun j => j.elim0, fun _ j => j.elim0⟩,
    fun j => j.elim0⟩

/-- a pair lies in the support `X` of `Pr(x, y)` iff `i ∈ S` or `j ∈ T`. -/
theorem mem_prSupport_iff {x y : LM} (p : Fin x.n × Fin y.n) :
    p ∈ BM.prSupport x y ↔ x.col p.1 = .m ∨ y.col p.2 = .m := by
  simp only [BM.prSupport, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact h
  · intro h; exact ⟨_, _, h, rfl⟩

/-- The support of `Pr(x, y)` lists each of its pairs once. -/
theorem nodup_prSupport (x y : LM) : (BM.prSupport x y).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => ((List.nodup_finRange _).filter _).map
    (fun _ _ h => (Prod.mk.inj h).2), ((List.nodup_finRange _).pairwise_of_forall_ne ?_)⟩
  intro i _ i' _ hne p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, -, rfl⟩ := hp
  obtain ⟨_, -, h⟩ := hp'
  exact hne (Prod.mk.inj h).1.symm

/-- `prIndex` is the inverse of `prPoint`. -/
theorem prIndex_eq_some_iff {x y : LM} (p : Fin x.n × Fin y.n) (k : Fin (BM.pr x y).n) :
    BM.prIndex x y p = some k ↔ BM.prPoint k = p := by
  refine List.finIdxOf?_eq_some_iff.trans ?_
  refine ⟨fun h => h.1, fun h => ⟨h, fun j hj hp => ?_⟩⟩
  have := (nodup_prSupport x y).getElem_inj_iff.1 (hp.trans h.symm)
  exact absurd this (Nat.ne_of_lt hj)

/-- `Pr(α, id)` lies over an inert map of `Fin_∗` when `α` does: the point `(i', j)` of
`Pr(x', y)` has the one preimage `(i, j)`, where `i` is the preimage of `i'`. -/
theorem inert_prAss_id {x x' : LM} (α : x ⟶ x') (hα : FinPointed.inert α.toAss.toFinPointed)
    (y : LM) : FinPointed.inert (BM.prAss α (𝟙 y)).toFinPointed := by
  intro k'
  obtain ⟨o, ho, hu⟩ := hα (BM.prPoint k').1
  change Option (Fin x.n) at o
  cases o with
  | none =>
    exact absurd (α.toAss.toFinPointed.hom.map_point.symm.trans ho)
      (by simp only [reduceCtorEq, not_false_eq_true])
  | some i =>
    have hfib : α.toAss.fibre (BM.prPoint k').1 = [i] :=
      BMInert.eq_singleton_of_nodup (α.toAss.nodup _) i fun t =>
        ⟨fun ht => Option.some_injective _ (hu (some t) ((α.toAss.mem_fibre t _).1 ht)),
          fun ht => ht ▸ (α.toAss.mem_fibre i _).2 ho⟩
    have hmem : x.col i = .m ∨ y.col (BM.prPoint k').2 = .m := by
      rcases (mem_prSupport_iff _).1 (List.get_mem (BM.prSupport x' y) k') with h | h
      · left
        obtain ⟨c, hc⟩ := α.coloring (BM.prPoint k').1
        rw [hfib, h] at hc
        cases c with
        | zero => simpa using hc
        | succ c => exact absurd (congrArg List.length hc) (by simp)
      · exact Or.inr h
    obtain ⟨k, hk⟩ : ∃ k, BM.prIndex x y (i, (BM.prPoint k').2) = some k := by
      cases h : BM.prIndex x y (i, (BM.prPoint k').2) with
      | none => exact absurd ((mem_prSupport_iff _).2 hmem) (List.finIdxOf?_eq_none_iff.1 h)
      | some k => exact ⟨k, rfl⟩
    have hkp : BM.prPoint k = (i, (BM.prPoint k').2) := (prIndex_eq_some_iff _ _).1 hk
    have hval (k₂ : Fin (BM.pr x y).n) (i₂ : Fin x'.n)
        (h : α.toAss.toFun (BM.prPoint k₂).1 = some i₂) :
        BM.prFun α (𝟙 y) k₂ = BM.prIndex x' y (i₂, (BM.prPoint k₂).2) := by
      rw [BM.prFun, h]
      rfl
    refine ⟨some k, ?_, ?_⟩
    · change BM.prFun α (𝟙 y) k = some k'
      rw [hval k (BM.prPoint k').1 (by rw [hkp]; exact ho), hkp]
      exact (prIndex_eq_some_iff _ _).2 rfl
    · intro o' ho'
      change Option (Fin (BM.pr x y).n) at o'
      cases o' with
      | none => exact absurd ho' (by simp [FinPointed.ofPartial, BM.prAss])
      | some k₂ =>
        change BM.prFun α (𝟙 y) k₂ = some k' at ho'
        cases hα₂ : α.toAss.toFun (BM.prPoint k₂).1 with
        | none =>
          rw [BM.prFun, hα₂] at ho'
          exact absurd ho' (by simp)
        | some i₂ =>
          rw [hval k₂ i₂ hα₂] at ho'
          have h2 := (prIndex_eq_some_iff _ _).1 ho'
          have h3 : i₂ = (BM.prPoint k').1 := (congrArg Prod.fst h2).symm
          have h4 : (BM.prPoint k₂).2 = (BM.prPoint k').2 := (congrArg Prod.snd h2).symm
          have h5 : (BM.prPoint k₂).1 = i :=
            Option.some_injective _ (hu (some (BM.prPoint k₂).1) (h3 ▸ hα₂))
          have h6 : BM.prPoint k₂ = BM.prPoint k := by
            rw [hkp]
            exact Prod.ext h5 h4
          have h7 := (prIndex_eq_some_iff (BM.prPoint k) k₂).2 h6
          rw [(prIndex_eq_some_iff (BM.prPoint k) k).2 rfl] at h7
          exact congrArg some (Option.some_injective _ h7).symm

/-- `Pr(-, X) : LM^⊗ → BM^⊗` sends inert edges of `LM^⊗` to inert edges of `BM^⊗`, for every
object `X` of `RM^⊗`. -/
theorem isInertOver_bmProj_pr (X : RM) (e : lmNerve.{u} _⦋1⦌) (he : IsInertOver lmProj e) :
    IsInertOver bmProj ((lift (𝟙 _) (const (rmVertex X)) ≫ prNerveMap).app _ e) := by
  have heq : (lift (𝟙 _) (const (rmVertex.{u} X)) ≫ prNerveMap).app _ e =
      ULift.up (ComposableArrows.mk₁ (BM.prFunctor.map
        ((e.down.map' 0 1, 𝟙 X.toLM) : (e.down.obj 0, X.toLM) ⟶ (e.down.obj 1, _)))) := by
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    change BM.prFunctor.map ((e.down.map' 0 1, RM.reverse.map (𝟙 X)) :
      ((e.down.obj 0, X.toLM) : LM × LM) ⟶ (e.down.obj 1, X.toLM)) = _
    rw [RM.reverse.map_id]
    rfl
  have hin : FinPointed.inert (BM.prAss (e.down.map' 0 1) (𝟙 X.toLM)).toFinPointed :=
    inert_prAss_id _ he.1 _
  rw [heq]
  exact ⟨hin, isCocartesianEdge_uliftFunctor_nerveMap (BM.toAss ⋙ Ass.toFinPointed) _
    (BMInert.bm_isCoCartesian_of_inert _ hin)⟩

end SSet.DisjointCopies

end
