import Canon.Lemmas.InfinityCat.CommutativeModules.SegalFiller
import Canon.Lemmas.InfinityCat.KanExtension.Dual
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Discrete cones that are limits relative to a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory.  A cone on a discrete category
in the opposite of `X` whose edges are coCartesian over edges with jointly invertible associated
functors is a colimit cone over the opposite of `p`: a limit cone over `p`.  The chains in the
join with `[r + 1]` are read backwards as a boundary and one horn of last index for each object.

## Main results

* `InfinityCat.NerveCone.isColimitOver_opFunctor_map_of_isEquivalence_pi_lift`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

namespace SegalCone

/-- A simplex of the standard simplex read backwards. -/
def revSimplex {m : ℕ} {d : SimplexCategoryᵒᵖ} (z : (Δ[m] : SSet.{u}).obj d) :
    (Δ[m] : SSet.{u}).obj d :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv z))

/-- The vertices of a simplex read backwards. -/
theorem asOrderHom_revSimplex {m : ℕ} {d : SimplexCategoryᵒᵖ} (z : (Δ[m] : SSet.{u}).obj d)
    (i : Fin (d.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom (revSimplex z) i = (SSet.stdSimplex.asOrderHom z i.rev).rev :=
  rfl

/-- Reading backwards twice changes nothing. -/
theorem revSimplex_revSimplex {m : ℕ} {d : SimplexCategoryᵒᵖ} (z : (Δ[m] : SSet.{u}).obj d) :
    revSimplex (revSimplex z) = z :=
  SSet.stdSimplex.ext _ _ fun i => by
    refine (asOrderHom_revSimplex _ i).trans ?_
    rw [asOrderHom_revSimplex, Fin.rev_rev, Fin.rev_rev]
    rfl

/-- Reading backwards commutes with reversed operators. -/
theorem revSimplex_map {m : ℕ} {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d')
    (z : (Δ[m] : SSet.{u}).obj d) :
    revSimplex ((Δ[m] : SSet.{u}).map φ z) =
      (Δ[m] : SSet.{u}).map (SimplexCategory.rev.map φ.unop).op (revSimplex z) :=
  SSet.stdSimplex.ext _ _ fun i => by
    change (SSet.stdSimplex.asOrderHom z (φ.unop.toOrderHom i.rev)).rev =
      (SSet.stdSimplex.asOrderHom z ((φ.unop.toOrderHom i.rev).rev).rev).rev
    rw [Fin.rev_rev]

variable {N X : SSet.{u}} {m : ℕ}

/-- A map into an opposite, restricted along a simplex and read backwards on a part of it. -/
def revDesc (B : (Δ[m] : SSet.{u}).Subcomplex) (A : N.Subcomplex) (E : Δ[m] ⟶ N)
    (h : ∀ d z, z ∈ B.obj d → E.app d (revSimplex z) ∈ A.obj d) (f : (A : SSet.{u}) ⟶ X.op) :
    (B : SSet.{u}) ⟶ X where
  app d := ↾fun z => opObjEquiv (f.app d ⟨_, h d z.1 z.2⟩)
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change opObjEquiv (f.app d' ⟨E.app d' (revSimplex ((Δ[m] : SSet.{u}).map φ z.1)), _⟩) =
      X.map φ (opObjEquiv (f.app d ⟨E.app d (revSimplex z.1), _⟩))
    have e : (⟨E.app d' (revSimplex ((Δ[m] : SSet.{u}).map φ z.1)),
        h d' _ (B.map φ z.2)⟩ : (A : SSet.{u}).obj d') =
        (A : SSet.{u}).map (SimplexCategory.rev.map φ.unop).op ⟨E.app d (revSimplex z.1),
          h d z.1 z.2⟩ :=
      Subtype.ext ((congrArg (E.app d') (revSimplex_map φ z.1)).trans
        (NatTrans.naturality_apply E _ _))
    refine (congrArg (fun a => opObjEquiv (f.app d' a)) e).trans
      ((congrArg opObjEquiv (NatTrans.naturality_apply f _ _)).trans ?_)
    rw [op_map, Equiv.apply_symm_apply]
    exact congrArg (fun r => X.map r _) (congrArg Quiver.Hom.op
      (SimplexCategory.rev_map_rev_map φ.unop))

/-- A map into an opposite, restricted along a simplex and read backwards. -/
def revRestrict (w : N ⟶ X.op) (E : Δ[m] ⟶ N) : Δ[m] ⟶ X where
  app d := ↾fun z => opObjEquiv (w.app d (E.app d (revSimplex z)))
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change opObjEquiv (w.app d' (E.app d' (revSimplex ((Δ[m] : SSet.{u}).map φ z)))) =
      X.map φ (opObjEquiv (w.app d (E.app d (revSimplex z))))
    rw [revSimplex_map, NatTrans.naturality_apply, NatTrans.naturality_apply, op_map,
      Equiv.apply_symm_apply]
    exact congrArg (fun r => X.map r _) (congrArg Quiver.Hom.op
      (SimplexCategory.rev_map_rev_map φ.unop))

/-- A simplex of the opposite, from one read backwards. -/
def revLift (θ : Δ[m] ⟶ X) : Δ[m] ⟶ X.op where
  app d := ↾fun z => opObjEquiv.symm (θ.app d (revSimplex z))
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change opObjEquiv.symm (θ.app d' (revSimplex ((Δ[m] : SSet.{u}).map φ z))) =
      X.op.map φ (opObjEquiv.symm (θ.app d (revSimplex z)))
    rw [revSimplex_map, NatTrans.naturality_apply, op_map, Equiv.apply_symm_apply]
    rfl

end SegalCone

open SegalCone SegalFiller

namespace NerveCone

variable {K : Type (max u v)} [Category.{v} K] [IsDiscrete K]

/-- The join of a discrete category with a linear order is thin. -/
theorem subsingleton_hom_join {m : ℕ} (a b : Join K (Fin m)) : Subsingleton (a ⟶ b) := by
  refine ⟨fun f g => ?_⟩
  cases f with
  | left a b f =>
    obtain ⟨g, rfl⟩ := (Join.inclLeft K (Fin m)).map_surjective g
    exact congrArg _ (Subsingleton.elim f g)
  | right a b f =>
    obtain ⟨g, rfl⟩ := (Join.inclRight K (Fin m)).map_surjective g
    exact congrArg _ (Subsingleton.elim f g)
  | edge c d => exact Subsingleton.elim _ _

/-- A chain in the join of a discrete category with a linear order is given by its objects. -/
theorem chain_ext {m d : ℕ} {x y : ComposableArrows (Join K (Fin m)) d}
    (h : ∀ i, x.obj i = y.obj i) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => (subsingleton_hom_join _ _).elim _ _

/-- The chain of the vertices `right j`. -/
def freeChain (K : Type (max u v)) [Category.{v} K] (r : ℕ) :
    Δ[r] ⟶ nerve (Join K (Fin (r + 1))) :=
  SSet.yonedaEquiv.symm (show ComposableArrows _ r from Join.inclRight K (Fin (r + 1)))

/-- The chain from `left c` through the vertices `right j`. -/
def leftChain {r : ℕ} (c : K) : Δ[r + 1] ⟶ nerve (Join K (Fin (r + 1))) :=
  SSet.yonedaEquiv.symm ((show ComposableArrows _ r from
    Join.inclRight K (Fin (r + 1))).precomp (Join.edge c (0 : Fin (r + 1))))

variable {r : ℕ}

omit [IsDiscrete K] in
/-- The objects of a chain of the vertices `right j`. -/
theorem freeChain_obj {d : SimplexCategoryᵒᵖ} (z : (Δ[r] : SSet.{max u v}).obj d)
    (i : Fin (d.unop.len + 1)) :
    ((freeChain K r).app d z).obj i = .right (SSet.stdSimplex.asOrderHom z i) :=
  rfl

omit [IsDiscrete K] in
/-- The objects of a chain from `left c`. -/
theorem leftChain_obj {d : SimplexCategoryᵒᵖ} (c : K) (z : (Δ[r + 1] : SSet.{max u v}).obj d)
    (i : Fin (d.unop.len + 1)) :
    ((leftChain c).app d z).obj i =
      Fin.cases (Join.left c) Join.right (SSet.stdSimplex.asOrderHom z i) := by
  change ComposableArrows.Precomp.obj _ _ (SSet.stdSimplex.asOrderHom z i) = _
  rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z i) with h | ⟨j, h⟩ <;> rw [h] <;> rfl

/-- Every chain is one of vertices `right j` or one from a `left c`. -/
theorem exists_chain {d : ℕ} (x : (nerve (Join K (Fin (r + 1)))) _⦋d⦌) :
    (∃ z, (freeChain K r).app _ z = x) ∨
      ∃ (c : K) (z : (Δ[r + 1] : SSet.{max u v}) _⦋d⦌),
        (leftChain c).app _ z = x ∧ SSet.stdSimplex.asOrderHom z 0 = 0 := by
  have hmono : ∀ {i j : Fin (d + 1)} {a b : Fin (r + 1)}, i ≤ j → x.obj i = .right a →
      x.obj j = .right b → a ≤ b := fun {i j a b} h hi hj => by
    have f : x.obj i ⟶ x.obj j := x.map (homOfLE h)
    rw [hi, hj] at f
    exact leOfHom f.down
  have hright : ∀ {i j : Fin (d + 1)} {a : Fin (r + 1)}, i ≤ j → x.obj i = .right a →
      ∃ b, x.obj j = .right b := fun {i j a} h hi => by
    have f : x.obj i ⟶ x.obj j := x.map (homOfLE h)
    rw [hi] at f
    rcases hj : x.obj j with c | b
    · rw [hj] at f
      exact (Join.false_of_right_to_left f).elim
    · exact ⟨b, rfl⟩
  rcases h₀ : x.obj 0 with c | a
  · let pos : Fin (d + 1) → Fin (r + 2) := fun i =>
      match x.obj i with
      | .left _ => 0
      | .right j => j.succ
    refine Or.inr ⟨c, SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨pos, fun i j hij => ?_⟩), chain_ext fun i => ?_, ?_⟩
    · dsimp only [pos]
      rcases hi : x.obj i with c' | a
      · exact Fin.zero_le _
      · obtain ⟨b, hj⟩ := hright hij hi
        rw [hj]
        exact Fin.succ_le_succ_iff.2 (hmono hij hi hj)
    · refine (leftChain_obj c _ i).trans ?_
      change Fin.cases (motive := fun _ => Join K (Fin (r + 1))) (Join.left c) Join.right (pos i) = _
      dsimp only [pos]
      have f : x.obj 0 ⟶ x.obj i := x.map (homOfLE (Fin.zero_le i))
      rw [h₀] at f
      rcases hi : x.obj i with c' | a
      · rw [hi] at f
        rw [Fin.cases_zero]
        exact congrArg Join.left (IsDiscrete.eq_of_hom f.down)
      · rw [Fin.cases_succ]
    · change pos 0 = 0
      dsimp only [pos]
      rw [h₀]
  · choose pos hpos using fun i => hright (Fin.zero_le i) h₀
    exact Or.inl ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨pos, fun i j hij => hmono hij (hpos i) (hpos j)⟩), chain_ext fun i => (hpos i).symm⟩

omit [IsDiscrete K] in
/-- A chain of vertices `right j` read backwards from the boundary lies in the rim. -/
theorem freeChain_mem_rim {d : SimplexCategoryᵒᵖ} {z : (Δ[r] : SSet.{max u v}).obj d}
    (hz : z ∈ (∂Δ[r] : (Δ[r] : SSet.{max u v}).Subcomplex).obj d) :
    (freeChain K r).app d (revSimplex z) ∈ (rim K r).obj d := by
  obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range _).1 hz
  refine ⟨l.rev, fun i hi => hl ⟨i.rev, ?_⟩⟩
  have h := Join.right.inj ((freeChain_obj _ i).symm.trans hi)
  rw [asOrderHom_revSimplex] at h
  exact Fin.rev_injective h

omit [IsDiscrete K] in
/-- A chain from `left c` read backwards from the horn lies in the rim. -/
theorem leftChain_mem_rim (c : K) {d : SimplexCategoryᵒᵖ}
    {z : (Δ[r + 2] : SSet.{max u v}).obj d} (hz : z ∈ (lastHorn r).obj d) :
    (leftChain c).app d (revSimplex z) ∈ (rim K (r + 1)).obj d := by
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 hz
  obtain ⟨j, hj⟩ : ∃ j : Fin (r + 2), j.succ = l.rev :=
    Fin.exists_succ_eq.2 fun h => hl (Or.inr (Fin.rev_injective (h.trans (Fin.rev_last _).symm)))
  refine ⟨j, fun i hi => hl (Or.inl ⟨i.rev, ?_⟩)⟩
  rw [leftChain_obj] at hi
  rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom (revSimplex z) i) with h | ⟨k, h⟩ <;>
    rw [h] at hi
  · exact absurd hi nofun
  · rw [Fin.cases_succ] at hi
    obtain rfl := Join.right.inj hi
    rw [asOrderHom_revSimplex, hj] at h
    exact Fin.rev_injective h

/-- The face of a chain from `left c` opposite to `left c`. -/
theorem leftChain_lastFace (c : K) {d : SimplexCategoryᵒᵖ}
    (z : (Δ[r + 1] : SSet.{max u v}).obj d) :
    (leftChain c).app d (revSimplex ((lastFace r).app d z)) =
      (freeChain K (r + 1)).app d (revSimplex z) := by
  refine chain_ext fun i => ?_
  rw [leftChain_obj, freeChain_obj, asOrderHom_revSimplex, asOrderHom_lastFace,
    Fin.rev_castSucc, Fin.cases_succ, ← asOrderHom_revSimplex]

omit [IsDiscrete K] in
/-- The chains of vertices `right j` are jointly injective. -/
theorem freeChain_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((freeChain K r).app d) := fun _ _ h =>
  SSet.stdSimplex.ext _ _ fun i =>
    Join.right.inj (congrArg (fun x : ComposableArrows _ _ => x.obj i) h)

variable {X S : SSet.{max u v}} {p : X ⟶ S}

/-- **Discrete limit cones.**  A cone on a discrete category in the opposite of a coCartesian
fibration, whose edges are coCartesian over edges with jointly invertible associated functors, is
a colimit cone over the opposite. -/
theorem isColimitOver_opFunctor_map_of_isEquivalence_pi_lift [Quasicategory S]
    (hp : IsCoCartesianFibration p) (F : nerve (Join K (Fin 1)) ⟶ X.op) {s : S _⦋0⦌}
    {t : K → S _⦋0⦌} (φ : ∀ c, Edge s (t c))
    (G : ∀ c, (fibre p s : SSet.{max u v}) ⟶ fibre p (t c))
    (hG : ∀ c, IsAssociatedFunctor p (φ c) (G c)) (hE : IsEquivalence (Pi.lift G))
    (hs : p.app _ (opObjEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1))))) = s)
    (hφ : ∀ c, p.app _ (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) = (φ c).edge)
    (hcart : ∀ c, IsCoCartesianEdge p
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) :
    IsColimitOver (opFunctor.map p) F := by
  intro r f w hfw hf
  have hfw' : ∀ d (x : (rim K (r + 1) : SSet.{max u v}).obj d),
      p.app d (opObjEquiv (f.app d x)) = opObjEquiv (w.app d x.1) := fun d x =>
    congrArg opObjEquiv (congrArg (fun ψ => ψ.app d x) hfw)
  let a : (∂Δ[r + 1] : SSet.{max u v}) ⟶ X :=
    revDesc _ _ (freeChain K (r + 1)) (fun _ _ h => freeChain_mem_rim h) f
  let v := revRestrict w (freeChain K (r + 1))
  let Ψ : K → ((lastHorn r : SSet.{max u v}) ⟶ X) := fun c =>
    revDesc _ _ (leftChain c) (fun _ _ h => leftChain_mem_rim c h) f
  let T := fun c => revRestrict w (leftChain (r := r + 1) c)
  have hedge : ∀ c, (Ψ c).app _ (lastEdge r) =
      opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))) := fun c => by
    rw [← hf]
    refine congrArg (fun x => opObjEquiv (f.app _ x)) (Subtype.ext (chain_ext fun i => ?_))
    change ((leftChain c).app _ (revSimplex (lastEdge r).1)).obj i = _
    rw [leftChain_obj, asOrderHom_revSimplex]
    fin_cases i
    · change Fin.cases (motive := fun _ => Join K (Fin (r + 2))) (Join.left c) Join.right
        (Fin.last (r + 2)).rev = _
      rw [Fin.rev_last, Fin.cases_zero]
      rfl
    · change Fin.cases (motive := fun _ => Join K (Fin (r + 2))) (Join.left c) Join.right
        (Fin.last (r + 1)).castSucc.rev = _
      rw [Fin.rev_castSucc, Fin.rev_last, Fin.cases_succ]
      rfl
  obtain ⟨σ, Θ, hσa, hσv, hΘ⟩ := exists_filler_of_isEquivalence_pi_lift hp φ G hG hE a v Ψ T
    (by ext d z; exact hfw' d ⟨_, freeChain_mem_rim z.2⟩)
    (fun c => by ext d z; exact hfw' d ⟨_, leftChain_mem_rim c z.2⟩)
    (fun c => by ext d z; exact congrArg (fun x => opObjEquiv (w.app d x)) (leftChain_lastFace c z))
    (fun c => by
      ext d z
      exact congrArg (fun x => opObjEquiv (f.app d x)) (Subtype.ext (leftChain_lastFace c z.1)))
    (fun c => (hedge c).symm ▸ hcart c)
    (fun c => by
      refine Eq.trans ?_ (hφ c)
      rw [← hedge c]
      exact (hfw' _ ⟨_, leftChain_mem_rim c (lastEdge r).2⟩).symm)
    (by
      refine Eq.trans ?_ hs
      rw [← hf]
      refine Eq.trans ?_ (hfw' _ _).symm
      refine congrArg (fun x => opObjEquiv (w.app _ x)) (chain_ext fun i => ?_)
      change Join.right (Fin.last (r + 1)).rev = Join.right 0
      rw [Fin.rev_last])
  -- glue the fillers, read backwards
  have : Mono (freeChain K (r + 1)) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 (freeChain_injective d)
  let A : (nerve (Join K (Fin (r + 2)))).Subcomplex := Subcomplex.range (freeChain K (r + 1))
  let fA : (A : SSet.{max u v}) ⟶ X.op :=
    inv (Subcomplex.toRange (freeChain K (r + 1))) ≫ revLift σ
  have hfA : ∀ d z (h : (freeChain K (r + 1)).app d z ∈ A.obj d),
      fA.app d ⟨_, h⟩ = opObjEquiv.symm (σ.app d (revSimplex z)) := fun d z h =>
    congrArg ((revLift σ).app d) (congrArg (fun ψ => ψ.app d z)
      (IsIso.hom_inv_id (Subcomplex.toRange (freeChain K (r + 1)))))
  have hfAw : fA ≫ opFunctor.map p = A.ι ≫ w := by
    ext d ⟨_, ⟨z, rfl⟩⟩
    refine (congrArg ((opFunctor.map p).app d) (hfA d z _)).trans (opObjEquiv.injective ?_)
    refine (congrArg (fun ψ => ψ.app d (revSimplex z)) hσv).trans ?_
    exact congrArg (fun y => opObjEquiv (w.app d ((freeChain K (r + 1)).app d y)))
      (revSimplex_revSimplex z)
  have hθw : ∀ c, revLift (Θ c) ≫ opFunctor.map p = leftChain c ≫ w := fun c => by
    refine SSet.hom_ext fun d => ?_
    ext z
    refine opObjEquiv.injective ?_
    refine (congrArg (fun ψ => ψ.app d (revSimplex z)) (hΘ c).2.2).trans ?_
    exact congrArg (fun y => opObjEquiv (w.app d ((leftChain c).app d y))) (revSimplex_revSimplex z)
  obtain ⟨H, hHA, hHc, hHw⟩ := exists_glue_family A (fun c => leftChain c) fA
    (fun c => revLift (Θ c)) (opFunctor.map p) w hfAw hθw
    (fun c d z hz => by
      obtain ⟨y, hy⟩ := id hz
      have hz' : revSimplex z = (lastFace r).app d (revSimplex y) := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        have h := congrArg (fun x : ComposableArrows _ _ => x.obj i.rev) hy
        change ((freeChain K (r + 1)).app d y).obj i.rev = ((leftChain c).app d z).obj i.rev at h
        rw [freeChain_obj, leftChain_obj] at h
        refine (asOrderHom_revSimplex z i).trans (Eq.trans ?_ (asOrderHom_lastFace _ i).symm)
        rw [asOrderHom_revSimplex]
        rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z i.rev) with h' | ⟨k, h'⟩ <;>
          rw [h'] at h
        · exact absurd h nofun
        · rw [Fin.cases_succ] at h
          rw [h', Fin.rev_succ, Join.right.inj h]
      refine Eq.trans ?_
        ((congrArg (fA.app d) (Subtype.ext hy.symm)).trans (hfA d y ⟨y, rfl⟩)).symm
      exact congrArg opObjEquiv.symm ((congrArg ((Θ c).app d) hz').trans
        (congrArg (fun ψ => ψ.app d (revSimplex y)) (hΘ c).2.1)))
    (fun c c' d z z' hz h => by
      have hobj : ∀ i, ((leftChain c).app d z).obj i = ((leftChain c').app d z').obj i := fun i =>
        congrArg (fun x : ComposableArrows _ _ => x.obj i) h
      obtain ⟨i, hi⟩ : ∃ i, SSet.stdSimplex.asOrderHom z i = 0 := by
        by_contra h0
        push Not at h0
        choose k hk using fun i => Fin.exists_succ_eq.2 (h0 i)
        refine hz ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨k, fun i j hij =>
          Fin.succ_le_succ_iff.1 (by rw [hk i, hk j]; exact
            (SSet.stdSimplex.asOrderHom z).monotone hij)⟩), chain_ext fun i => ?_⟩
        rw [freeChain_obj, leftChain_obj, ← hk i, Fin.cases_succ]
        rfl
      obtain rfl : c = c' := by
        have h := hobj i
        rw [leftChain_obj, leftChain_obj, hi, Fin.cases_zero] at h
        rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z' i) with h' | ⟨k, h'⟩ <;>
          rw [h'] at h
        · exact Join.left.inj h
        · exact absurd h nofun
      obtain rfl : z = z' := SSet.stdSimplex.ext _ _ fun i => by
        have h := hobj i
        rw [leftChain_obj, leftChain_obj] at h
        rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z i) with h₁ | ⟨k, h₁⟩ <;>
          rcases Fin.eq_zero_or_eq_succ (SSet.stdSimplex.asOrderHom z' i) with h₂ | ⟨k', h₂⟩ <;>
          rw [h₁, h₂] at h
        · exact h₁.trans h₂.symm
        · exact absurd h nofun
        · exact absurd h nofun
        · exact h₁.trans ((congrArg Fin.succ (Join.right.inj h)).trans h₂.symm)
      rfl)
  have htop : (⊤ : (nerve (Join K (Fin (r + 2)))).Subcomplex) ≤
      A ⊔ ⨆ c, Subcomplex.range (leftChain c) := fun d x _ => by
    rcases exists_chain (d := d.unop.len) x with ⟨z, hz⟩ | ⟨c, z, hz, -⟩
    · exact Or.inl ⟨z, hz⟩
    · exact Or.inr (le_iSup (fun c => Subcomplex.range (leftChain c)) c d ⟨z, hz⟩)
  let G' : nerve (Join K (Fin (r + 2))) ⟶ X.op :=
    Subcomplex.lift (𝟙 _) (fun d x _ => htop d trivial) ≫ H
  refine ⟨G', ?_, by ext d x; exact congrArg (fun ψ => ψ.app d ⟨x, htop d trivial⟩) hHw⟩
  ext d ⟨x, hx⟩
  obtain ⟨l, hl⟩ := id hx
  rcases exists_chain (d := d.unop.len) x with ⟨z, rfl⟩ | ⟨c, z, rfl, hz0⟩
  · refine ((congrArg (fun ψ => ψ.app d ⟨_, ⟨z, rfl⟩⟩) hHA).trans (hfA d z ⟨z, rfl⟩)).trans
      (opObjEquiv.injective ?_)
    have hb : revSimplex z ∈ (∂Δ[r + 1] : (Δ[r + 1] : SSet.{max u v}).Subcomplex).obj d := by
      refine (mem_boundary_iff_notMem_range _).2 ⟨l.rev, ?_⟩
      rintro ⟨i, hi⟩
      refine hl i.rev ((freeChain_obj z i.rev).trans (congrArg Join.right ?_))
      exact Fin.rev_injective ((asOrderHom_revSimplex z i).symm.trans hi)
    refine (congrArg (fun ψ => ψ.app d ⟨_, hb⟩) hσa).trans ?_
    exact congrArg (fun y => opObjEquiv (f.app d y)) (Subtype.ext
      (congrArg ((freeChain K (r + 1)).app d) (revSimplex_revSimplex z)))
  · refine (congrArg (fun ψ => ψ.app d z) (hHc c)).trans (opObjEquiv.injective ?_)
    have hb : revSimplex z ∈ (lastHorn r).obj d := by
      intro hu
      rcases hu.ge (Set.mem_univ l.succ.rev) with ⟨i, hi⟩ | hi
      · refine hl i.rev ((leftChain_obj c z i.rev).trans ?_)
        rw [Fin.rev_injective ((asOrderHom_revSimplex z i).symm.trans hi), Fin.cases_succ]
      · exact Fin.succ_ne_zero l (Fin.rev_injective (hi.trans (Fin.rev_zero _).symm))
    refine (congrArg (fun ψ => ψ.app d ⟨_, hb⟩) (hΘ c).1).trans ?_
    exact congrArg (fun y => opObjEquiv (f.app d y)) (Subtype.ext
      (congrArg ((leftChain c).app d) (revSimplex_revSimplex z)))

end NerveCone

end InfinityCat
