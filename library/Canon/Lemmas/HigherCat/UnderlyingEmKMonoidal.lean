import Canon.HigherCat.GammaComplete
import Canon.HigherCat.KMonoidal
import Canon.HigherCat.UnderlyingEm
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.PrependIndex
import Canon.Lemmas.HigherCat.SelectIndex
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# The underlying `E_m`-monoidal structures are deloopings

For a symmetric monoidal complete k-fold Segal space `C` the diagram `underlyingEm m C` is an
`m`-monoidal complete k-fold Segal space in delooped form.  A slice in one of the first `m`
directions is a Segal space, as cutting the cells along that direction splits the set of cells; a
slice or a frozen diagram in the last `k` directions is one of a value of `C`; and a level with a
`0` among the first `m` entries is a level of `C⟨0⟩`, so weakly contractible.

## Main results

* `HigherCat.underlyingEm.isHybrid`, `HigherCat.underlyingEm.isJConnected`: `underlyingEm m C` is
  `m`-hybrid and connected.
* `HigherCat.underlyingEm.isKMonoidal`: `underlyingEm m C` is an `m`-fold delooping.
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory Limits

universe u

namespace HigherCat

open InfinityCat

variable {A : Type} [SmallCategory A] {p : ℕ}

/-- A functor with values in multi-indices keeps the values in an entry where it is constant. -/
theorem val_map_of_comp_eval_eq_const {Q : A ⥤ (Fin p → SimplexCategory)} {i : Fin p}
    {s : SimplexCategory} (hQ : Q ⋙ Pi.eval _ i = (Functor.const A).obj s) {a b : A} (g : a ⟶ b)
    (x : Fin ((Q.obj a i).len + 1)) : ((Q.map g i).toOrderHom x : ℕ) = (x : ℕ) := by
  have h : ∀ {u v : SimplexCategory} (e : u = s) (e' : s = v) (y : Fin (u.len + 1)),
      (((eqToHom e ≫ 𝟙 _ ≫ eqToHom e') : u ⟶ v).toOrderHom y : ℕ) = (y : ℕ) := by
    intro u v e e' y
    rw [Category.id_comp, eqToHom_trans]
    exact val_eqToHom_toOrderHom _ y
  exact (congrArg (fun t : Q.obj a i ⟶ Q.obj b i => (t.toOrderHom x : ℕ))
    (Functor.congr_hom hQ g)).trans (h _ _ x)

/-- A functor with values in multi-indices acts by the given map in an entry where it is the
identity. -/
theorem val_map_of_comp_eval_eq_id {Q : SimplexCategory ⥤ (Fin p → SimplexCategory)} {i : Fin p}
    (hQ : Q ⋙ Pi.eval _ i = 𝟭 SimplexCategory) {a b : SimplexCategory} (g : a ⟶ b)
    (x : Fin ((Q.obj a i).len + 1)) :
    ((Q.map g i).toOrderHom x : ℕ) = (g.toOrderHom
      (Fin.cast (congrArg (fun s : SimplexCategory => s.len + 1) (Functor.congr_obj hQ a)) x) :
        ℕ) := by
  have h : ∀ {u v : SimplexCategory} (e : u = a) (e' : b = v) (y : Fin (u.len + 1)),
      (((eqToHom e ≫ g ≫ eqToHom e') : u ⟶ v).toOrderHom y : ℕ) =
        (g.toOrderHom (Fin.cast (congrArg (fun s : SimplexCategory => s.len + 1) e) y) : ℕ) := by
    intro u v e e' y
    subst e e'
    simp
  exact (congrArg (fun t : Q.obj a i ⟶ Q.obj b i => (t.toOrderHom x : ℕ))
    (Functor.congr_hom hQ g)).trans (h _ _ x)

/-- A pointed map followed by the Segal morphism at a point that it reaches exactly once is the
Segal morphism at the point sent there. -/
theorem toGamma_map_comp_segalMorphism {a b : FinPtd.{0}} (φ : a ⟶ b) (γ : Fin b.card)
    (i : Fin a.card) (h : φ i = some γ) (hu : ∀ j, φ j = some γ → j = i) :
    FinPtd.toGamma.map φ ≫ SegalGamma.segalMorphism b.card γ =
      SegalGamma.segalMorphism a.card i := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext s
  have key : ∀ s : Fin (a.card + 1),
      (if (((FinPtd.gammaHom φ).hom.toFun s : Fin (b.card + 1)) : ℕ) = γ.succ.val
          then (1 : Fin 2) else 0) = if (s : ℕ) = i.succ.val then (1 : Fin 2) else 0 := by
    intro s
    induction s using Fin.cases with
    | zero =>
      exact (if_neg (Nat.succ_ne_zero _).symm).trans (if_neg (Nat.succ_ne_zero _).symm).symm
    | succ j =>
      have hj : (((FinPtd.gammaHom φ).hom.toFun j.succ : Fin (b.card + 1)) : ℕ) = γ.succ.val ↔
          φ j = some γ := by
        change (((φ j).elim 0 Fin.succ : Fin (b.card + 1)) : ℕ) = γ.succ.val ↔ _
        cases φ j with
        | none => simp
        | some x => simp [Fin.ext_iff]
      by_cases hji : j = i
      · subst hji
        exact (if_pos (hj.2 h)).trans (if_pos rfl).symm
      · exact (if_neg fun h' => hji (hu j (hj.1 h'))).trans
          (if_neg fun h' => hji (Fin.succ_injective _ (Fin.ext h'))).symm
  exact key s

variable {k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k}

/-- A functor from the opposite of the simplex category to `Γ` that takes `⦋0⦌` to `⟨0⟩` and the
two intervals of `⦋m + l⦌` to a splitting gives Segal spaces from a symmetric monoidal fold
Segal space with Kan levels. -/
theorem IsSymmetricMonoidal.isSegalSpace_of_splitting (hC : IsSymmetricMonoidal C)
    (kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K))
    (Φ : SimplexCategoryᵒᵖ ⥤ SegalGamma) (h0 : Φ.obj (op ⦋0⦌) = (0 : ℕ))
    (hΦ : ∀ (m l : ℕ) (hl : ∀ b : Bool, cond b m 0 + cond b l m ≤ m + l),
      ∃ e : (Σ b : Bool, Fin (Φ.obj (op ⦋cond b l m⦌))) ≃ Fin (Φ.obj (op ⦋m + l⦌)),
        ∀ b γ, Φ.map (SimplexCategory.subinterval (n := m + l) (cond b m 0) (cond b l m)
            (hl b)).op ≫ SegalGamma.segalMorphism _ γ =
          SegalGamma.segalMorphism _ (e ⟨b, γ⟩))
    (κ : (Fin k → SimplexCategory)ᵒᵖ) :
    IsSegalSpace ((Φ ⋙ C) ⋙ (evaluation _ _).obj κ) := by
  refine ⟨fun l => kC _ _, fun m l => ?_⟩
  have k₁ : SSet.KanComplex (((Φ ⋙ C) ⋙ (evaluation _ _).obj κ) _⦋m⦌) := kC _ _
  have k₂ : SSet.KanComplex (((Φ ⋙ C) ⋙ (evaluation _ _).obj κ) _⦋l⦌) := kC _ _
  have k₀ : SSet.KanComplex (((Φ ⋙ C) ⋙ (evaluation _ _).obj κ) _⦋0⦌) := kC _ _
  have hz : IsWeakEquivalence (toUnit (((Φ ⋙ C) ⋙ (evaluation _ _).obj κ) _⦋0⦌)) := by
    change IsWeakEquivalence (toUnit ((C.obj (Φ.obj (op ⦋0⦌))).obj κ))
    rw [h0]
    exact hC.isWeakEquivalence_toUnit_obj_zero κ
  refine IsHomotopyPullback.of_isWeakEquivalence_lift_tensor hz
    (map_subinterval_comp_map_const _ m l) ?_
  have hl : ∀ b : Bool, cond b m 0 + cond b l m ≤ m + l := by rintro (_ | _) <;> simp
  obtain ⟨e, he⟩ := hΦ m l hl
  exact isWeakEquivalence_lift_of_pi_lift_bool
    (fun b => (C.obj (Φ.obj (op ⦋cond b l m⦌))).obj κ)
    (fun b => (C.map (Φ.map (SimplexCategory.subinterval (n := m + l) (cond b m 0) (cond b l m)
      (hl b)).op)).app κ)
    (hC.isWeakEquivalence_pi_lift_map_app kC _ _ e he κ)

/-- Cutting the cells along a direction in which a multi-index varies freely, all other entries
being fixed, splits the cells of `m + l` intervals into those of `m` and of `l`. -/
theorem exists_splitting_cut {Q : SimplexCategory ⥤ (Fin p → SimplexCategory)} (i : Fin p)
    (hi : Q ⋙ Pi.eval _ i = 𝟭 SimplexCategory) (t : Fin p → SimplexCategory)
    (ht : ∀ j, j ≠ i → Q ⋙ Pi.eval _ j = (Functor.const _).obj (t j)) (m l : ℕ)
    (hl : ∀ b : Bool, cond b m 0 + cond b l m ≤ m + l) :
    let Φ := ((Q ⋙ DeltaN.lift.{0} p).op ⋙ DeltaN.cut.{0} p) ⋙ FinPtd.toGamma.{0}
    ∃ e : (Σ b : Bool, Fin (Φ.obj (op ⦋cond b l m⦌))) ≃ Fin (Φ.obj (op ⦋m + l⦌)),
      ∀ b γ, Φ.map (SimplexCategory.subinterval (n := m + l) (cond b m 0) (cond b l m)
          (hl b)).op ≫ SegalGamma.segalMorphism _ γ =
        SegalGamma.segalMorphism _ (e ⟨b, γ⟩) := by
  intro Φ
  let shift : Bool → Fin p → ℕ := fun b j => if j = i then cond b m 0 else 0
  let f : ∀ b : Bool, DeltaN.of.{0} (Q.obj ⦋cond b l m⦌) ⟶ DeltaN.of (Q.obj ⦋m + l⦌) := fun b =>
    Q.map (SimplexCategory.subinterval (n := m + l) (cond b m 0) (cond b l m) (hl b))
  have hlen : ∀ x : ℕ, (Q.obj ⦋x⦌ i).len = x := fun x =>
    congrArg SimplexCategory.len (Functor.congr_obj hi ⦋x⦌)
  have hlen' : ∀ (x y : ℕ) (j : Fin p), j ≠ i → (Q.obj ⦋x⦌ j).len = (Q.obj ⦋y⦌ j).len :=
    fun x y j hj => (congrArg SimplexCategory.len (Functor.congr_obj (ht j hj) ⦋x⦌)).trans
      (congrArg SimplexCategory.len (Functor.congr_obj (ht j hj) ⦋y⦌)).symm
  have hval : ∀ b j (x : Fin ((Q.obj ⦋cond b l m⦌ j).len + 1)),
      ((f b j).toOrderHom x : ℕ) = (x : ℕ) + shift b j := by
    intro b j x
    by_cases hj : j = i
    · subst hj
      refine (val_map_of_comp_eval_eq_id hi _ x).trans ?_
      simp only [shift, if_pos]
      rfl
    · simp only [shift, if_neg hj, Nat.add_zero]
      exact val_map_of_comp_eval_eq_const (ht j hj) _ x
  let covers : ∀ b, DeltaN.Cell (Q.obj ⦋m + l⦌) → DeltaN.Cell (Q.obj ⦋cond b l m⦌) → Prop :=
    fun b c d => ∀ j, (c j : ℕ) = (d j : ℕ) + shift b j
  have hcut : ∀ b c d, (DeltaN.cut.{0} p).map (f b).op (DeltaN.cellEquiv _ c) =
      some (DeltaN.cellEquiv _ d) ↔ covers b c d := by
    intro b c d
    refine (DeltaN.cut_map_eq_some_iff (f b) c d).trans (forall_congr' fun j => ?_)
    rw [Fin.le_def, Fin.le_def]
    have h1 := hval b j (d j).castSucc
    have h2 := hval b j (d j).succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢
    omega
  have hex : ∀ b d, ∃ c, covers b c d := fun b d => by
    refine ⟨fun j => ⟨(d j : ℕ) + shift b j, ?_⟩, fun j => rfl⟩
    have hd := (d j).isLt
    by_cases hj : j = i
    · subst hj
      have := hlen (cond b l m)
      have := hlen (m + l)
      have := hl b
      simp only [shift, if_pos]
      omega
    · have := hlen' (cond b l m) (m + l) j hj
      simp only [shift, if_neg hj]
      omega
  choose c hc using hex
  let e₀ : (Σ b, DeltaN.Cell (Q.obj ⦋cond b l m⦌)) → DeltaN.Cell (Q.obj ⦋m + l⦌) :=
    fun x => c x.1 x.2
  have he₀ : Function.Bijective e₀ := by
    constructor
    · rintro ⟨b, d⟩ ⟨b', d'⟩ h
      have h' : ∀ j, (d j : ℕ) + shift b j = (d' j : ℕ) + shift b' j := fun j => by
        rw [← hc b d j, ← hc b' d' j]
        exact congrArg (fun x : DeltaN.Cell _ => (x j : ℕ)) h
      have hb : b = b' := by
        have hi' := h' i
        have h1 := (d i).isLt
        have h2 := (d' i).isLt
        have h3 := hlen (cond b l m)
        have h4 := hlen (cond b' l m)
        simp only [shift, if_pos] at hi'
        cases b <;> cases b' <;> first | rfl | (simp only [cond_false, cond_true] at *; omega)
      subst hb
      exact Sigma.ext rfl (heq_of_eq (funext fun j => Fin.ext (Nat.add_right_cancel (h' j))))
    · intro c₁
      have hm := hlen (m + l)
      have hci := (c₁ i).isLt
      obtain ⟨b, hb, hb'⟩ : ∃ b : Bool, cond b m 0 ≤ (c₁ i : ℕ) ∧
          (c₁ i : ℕ) < cond b m 0 + cond b l m := by
        by_cases h : (c₁ i : ℕ) < m
        · exact ⟨false, Nat.zero_le _, by simpa using h⟩
        · exact ⟨true, by simpa using h, by simp only [cond_true]; omega⟩
      have hs : ∀ j, shift b j ≤ (c₁ j : ℕ) ∧
          (c₁ j : ℕ) - shift b j < (Q.obj ⦋cond b l m⦌ j).len := by
        intro j
        by_cases hj : j = i
        · subst hj
          have := hlen (cond b l m)
          simp only [shift, if_pos]
          omega
        · have := hlen' (cond b l m) (m + l) j hj
          have := (c₁ j).isLt
          simp only [shift, if_neg hj]
          omega
      refine ⟨⟨b, fun j => ⟨_, (hs j).2⟩⟩, funext fun j => Fin.ext ?_⟩
      exact (hc b _ j).trans (Nat.sub_add_cancel (hs j).1)
  let e : (Σ b : Bool, Fin (DeltaN.numCells (Q.obj ⦋cond b l m⦌))) ≃
      Fin (DeltaN.numCells (Q.obj ⦋m + l⦌)) :=
    (Equiv.sigmaCongrRight fun b => (DeltaN.cellEquiv (Q.obj ⦋cond b l m⦌)).symm).trans
      ((Equiv.ofBijective e₀ he₀).trans (DeltaN.cellEquiv _))
  refine ⟨e, fun b γ => ?_⟩
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (Q.obj ⦋cond b l m⦌)).surjective γ
  have he : e ⟨b, DeltaN.cellEquiv _ d⟩ = DeltaN.cellEquiv _ (c b d) := by
    simp [e, e₀]
  refine toGamma_map_comp_segalMorphism ((DeltaN.cut.{0} p).map (f b).op) _ _ ?_ fun j hj => ?_
  · exact (congrArg ((DeltaN.cut.{0} p).map (f b).op) he).trans ((hcut b _ d).2 (hc b d))
  · obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv (Q.obj ⦋m + l⦌)).surjective j
    exact (congrArg (DeltaN.cellEquiv _) (funext fun a => Fin.ext
      (((hcut b c' d).1 hj a).trans (hc b d a).symm))).trans he.symm

variable {m : ℕ}

/-- Along a functor to multi-indices whose first `m` entries are constant, the underlying
structure is a value of `C`. -/
theorem comp_underlyingEm_of_head_eq_const (F : A ⥤ (Fin (m + k) → SimplexCategory))
    (I : Fin m → SimplexCategory) (h : F ⋙ headIndex m k = (Functor.const A).obj I) :
    F.op ⋙ underlyingEm m C = (F ⋙ tailIndex m k).op ⋙ C.obj (DeltaN.numCells I : ℕ) := by
  have hconst : ((F ⋙ headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m) ⋙
      FinPtd.toGamma.{0} = (Functor.const (C := SegalGamma) Aᵒᵖ).obj (DeltaN.numCells I : ℕ) := by
    rw [← Functor.assoc F (headIndex m k), h]
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
    exact (congrArg FinPtd.toGamma.{0}.map
      ((DeltaN.cut.{0} m).map_id (op (DeltaN.of I)))).trans (FinPtd.toGamma.{0}.map_id _)
  change Functor.prod' (((F ⋙ headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m) ⋙
      FinPtd.toGamma.{0}) (F ⋙ tailIndex m k).op ⋙ Functor.uncurry.obj C = _
  rw [hconst]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  change (C.map (𝟙 _)).app _ ≫ (C.obj _).map _ = (C.obj _).map _
  rw [C.map_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- Along a functor to multi-indices whose last `k` entries are constant, the underlying
structure is one level of the values of `C`. -/
theorem comp_underlyingEm_of_tail_eq_const (F : A ⥤ (Fin (m + k) → SimplexCategory))
    (κ : Fin k → SimplexCategory) (h : F ⋙ tailIndex m k = (Functor.const A).obj κ) :
    F.op ⋙ underlyingEm m C = ((((F ⋙ headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙
      DeltaN.cut.{0} m) ⋙ FinPtd.toGamma.{0}) ⋙ C) ⋙ (evaluation _ _).obj (op κ) := by
  change Functor.prod' (((F ⋙ headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m) ⋙
      FinPtd.toGamma.{0}) (F ⋙ tailIndex m k).op ⋙ Functor.uncurry.obj C = _
  rw [h]
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  change (C.map _).app _ ≫ (C.obj _).map (𝟙 _) = (C.map _).app _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The first entries of a selection of entries. -/
theorem comp_headIndex_eval (F : A ⥤ (Fin (m + k) → SimplexCategory)) (i : Fin m) :
    (F ⋙ headIndex m k) ⋙ Pi.eval _ i = F ⋙ Pi.eval _ (Fin.castAdd k i) := by
  rw [Functor.assoc, headIndex, selectIndex_comp_eval]
  rfl

/-- The last entries of a selection of entries. -/
theorem comp_tailIndex_eval (F : A ⥤ (Fin (m + k) → SimplexCategory)) (j : Fin k) :
    (F ⋙ tailIndex m k) ⋙ Pi.eval _ j = F ⋙ Pi.eval _ (Fin.natAdd m j) := by
  rw [Functor.assoc, tailIndex, selectIndex_comp_eval]
  rfl

/-- A level with a `0` among the first `m` entries is weakly contractible. -/
theorem underlyingEm.isWeakEquivalence_toUnit_obj (hC : IsSymmetricMonoidal C)
    (K : Fin (m + k) → SimplexCategory) (i : Fin m) (h : (K (Fin.castAdd k i)).len = 0) :
    IsWeakEquivalence (toUnit ((underlyingEm m C).obj (op K))) := by
  have e : DeltaN.numCells ((headIndex m k).obj K) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
  change IsWeakEquivalence
    (toUnit ((C.obj (DeltaN.numCells ((headIndex m k).obj K) : ℕ)).obj _))
  rw [e]
  exact hC.isWeakEquivalence_toUnit_obj_zero _

/-- Every map of the diagram behind a `0` among the first `m` places is a weak equivalence. -/
theorem underlyingEm.isWeakEquivalence_map_freeze (hC : IsSymmetricMonoidal C) (i : Fin m)
    (K : Fin (m + k) → SimplexCategory) {x y : (Fin (m + k) → SimplexCategory)ᵒᵖ} (f : x ⟶ y) :
    IsWeakEquivalence (((freezeFunctor (Fin.castAdd k i) K).op ⋙ underlyingEm m C).map f) := by
  have h : ∀ z : Fin (m + k) → SimplexCategory,
      ((freezeFunctor (Fin.castAdd k i) K).obj z (Fin.castAdd k i)).len = 0 := fun z => by
    rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl]
  refine IsWeakEquivalence.of_comp_right
    (underlyingEm.isWeakEquivalence_toUnit_obj hC _ i (h y.unop)) ?_
  exact (congrArg IsWeakEquivalence (toUnit_unique _ (toUnit _))).mpr
    (underlyingEm.isWeakEquivalence_toUnit_obj hC _ i (h x.unop))

/-- Freezing one of the last `k` places fixes the first `m` entries. -/
theorem freezeFunctor_natAdd_comp_headIndex (j : Fin k) (K : Fin (m + k) → SimplexCategory) :
    freezeFunctor (Fin.natAdd m j) K ⋙ headIndex m k =
      (Functor.const _).obj ((headIndex m k).obj K) := by
  refine Functor.pi_ext _ _ fun a => ?_
  rw [comp_headIndex_eval, freezeFunctor, Functor.pi'_eval,
    if_pos (Fin.lt_def.2 (by simp; omega))]
  rfl

/-- Freezing one of the last `k` places freezes the place among the last entries. -/
theorem freezeFunctor_natAdd_comp_tailIndex (j : Fin k) (K : Fin (m + k) → SimplexCategory) :
    freezeFunctor (Fin.natAdd m j) K ⋙ tailIndex m k =
      tailIndex m k ⋙ freezeFunctor j ((tailIndex m k).obj K) := by
  refine Functor.pi_ext _ _ fun a => ?_
  rw [comp_tailIndex_eval, freezeFunctor, Functor.pi'_eval, Functor.assoc, freezeFunctor,
    Functor.pi'_eval]
  have h1 : Fin.natAdd m a < Fin.natAdd m j ↔ a < j := Nat.add_lt_add_iff_left
  have h2 : Fin.natAdd m a = Fin.natAdd m j ↔ a = j := by simp [Fin.ext_iff]
  by_cases ha : a < j
  · rw [if_pos ha, if_pos (h1.2 ha)]
    rfl
  · by_cases ha' : a = j
    · rw [if_neg ha, if_neg (mt h1.1 ha), if_pos ha', if_pos (h2.2 ha')]
      rfl
    · rw [if_neg ha, if_neg (mt h1.1 ha), if_neg ha', if_neg (mt h2.1 ha'), tailIndex,
        selectIndex_comp_eval]
      rfl

/-- A slice in one of the last `k` directions is a slice of a value of `C`. -/
theorem underlyingEm.slice_natAdd (j : Fin k) (K : Fin (m + k) → SimplexCategory) :
    (underlyingEm m C).slice (Fin.natAdd m j) K =
      (C.obj (DeltaN.numCells ((headIndex m k).obj K) : ℕ)).slice j
        ((tailIndex m k).obj K) := by
  refine (comp_underlyingEm_of_head_eq_const _ ((headIndex m k).obj K) ?_).trans
    (congrArg (fun T => Functor.op T ⋙ C.obj (DeltaN.numCells ((headIndex m k).obj K) : ℕ)) ?_)
  · refine Functor.pi_ext _ _ fun a => ?_
    rw [comp_headIndex_eval, sliceFunctor, Functor.pi'_eval,
      if_neg (Fin.ne_of_val_ne (by simp; omega))]
    rfl
  · refine Functor.pi_ext _ _ fun a => ?_
    rw [comp_tailIndex_eval, sliceFunctor, Functor.pi'_eval, sliceFunctor, Functor.pi'_eval]
    by_cases ha : a = j
    · rw [if_pos ha, if_pos (congrArg _ ha)]
    · rw [if_neg ha, if_neg fun h => ha (Fin.natAdd_injective _ _ h)]
      rfl

/-- A slice in one of the first `m` directions is a Segal space. -/
theorem underlyingEm.isSegalSpace_slice_castAdd (hC : IsSymmetricMonoidal C)
    (kC : ∀ (m : SegalGamma) K, SSet.KanComplex ((C.obj m).obj K)) (i : Fin m)
    (K : Fin (m + k) → SimplexCategory) :
    IsSegalSpace ((underlyingEm m C).slice (Fin.castAdd k i) K) := by
  have ht : sliceFunctor (Fin.castAdd k i) K ⋙ tailIndex m k =
      (Functor.const _).obj ((tailIndex m k).obj K) := by
    refine Functor.pi_ext _ _ fun a => ?_
    rw [comp_tailIndex_eval, sliceFunctor, Functor.pi'_eval,
      if_neg (Fin.ne_of_val_ne (by simp; omega))]
    rfl
  have hi : (sliceFunctor (Fin.castAdd k i) K ⋙ headIndex m k) ⋙ Pi.eval _ i =
      𝟭 SimplexCategory := by
    rw [comp_headIndex_eval, sliceFunctor, Functor.pi'_eval, if_pos rfl]
  have hne : ∀ a, a ≠ i → (sliceFunctor (Fin.castAdd k i) K ⋙ headIndex m k) ⋙ Pi.eval _ a =
      (Functor.const _).obj ((headIndex m k).obj K a) := fun a ha => by
    rw [comp_headIndex_eval, sliceFunctor, Functor.pi'_eval,
      if_neg fun h => ha (Fin.castAdd_injective _ _ h)]
    rfl
  change IsSegalSpace ((sliceFunctor (Fin.castAdd k i) K).op ⋙ underlyingEm m C)
  rw [comp_underlyingEm_of_tail_eq_const _ _ ht]
  refine hC.isSegalSpace_of_splitting kC _ ?_ (fun a b hab => ?_) _
  · refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_ :
      DeltaN.numCells ((sliceFunctor (Fin.castAdd k i) K ⋙ headIndex m k).obj ⦋0⦌) = 0)
    exact congrArg SimplexCategory.len (Functor.congr_obj hi ⦋0⦌)
  · exact exists_splitting_cut i hi _ hne a b hab

/-- The `E_m`-monoidal structure underlying a symmetric monoidal complete `k`-fold Segal space is
an `m`-hybrid `(m + k)`-fold Segal space. -/
theorem underlyingEm.isHybrid (m : ℕ) (hC : IsSymmetricMonoidalComplete C) :
    IsHybrid m (underlyingEm m C) := by
  have kC : ∀ (a : SegalGamma) K, SSet.KanComplex ((C.obj a).obj K) :=
    fun a K => (hC.2 a).2.1 K.unop
  refine ⟨⟨fun i K => ?_, fun i K => ?_⟩, fun _ => kC _ _, fun i hi K => ?_, fun i hi => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact underlyingEm.isSegalSpace_slice_castAdd hC.1 kC i K
    · rw [underlyingEm.slice_natAdd]
      exact (hC.2 _).1.1 i _
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact fun x => underlyingEm.isWeakEquivalence_map_freeze hC.1 i K _
    · rw [comp_underlyingEm_of_head_eq_const _ _ (freezeFunctor_natAdd_comp_headIndex i K),
        freezeFunctor_natAdd_comp_tailIndex]
      exact fun x => ((hC.2 _).1.2 i _).isWeakEquivalence_map rfl _
  · obtain ⟨i, rfl⟩ : ∃ a : Fin k, Fin.natAdd m a = i := by
      induction i using Fin.addCases with
      | left a => exact absurd hi (by simp)
      | right a => exact ⟨a, rfl⟩
    have e : (tailIndex m k).obj (zeroAfter (Fin.natAdd m i) K) =
        zeroAfter i ((tailIndex m k).obj K) := by
      funext a
      change (if Fin.natAdd m i < Fin.natAdd m a then ⦋0⦌ else K (Fin.natAdd m a)) =
        if i < a then ⦋0⦌ else K (Fin.natAdd m a)
      exact if_congr Nat.add_lt_add_iff_left rfl rfl
    rw [underlyingEm.slice_natAdd, e]
    exact (hC.2 _).2.2 i _
  · obtain ⟨i, rfl⟩ : ∃ a : Fin m, Fin.castAdd k a = i := ⟨⟨i, by omega⟩, rfl⟩
    intro K
    refine ⟨PUnit, ?_⟩
    have hz : ∀ x : Fin (m + k) → SimplexCategory,
        ((freezeFunctor (Fin.castAdd k i) K).obj x (Fin.castAdd k i)).len = 0 := fun x => by
      rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl]
    refine ⟨{ app := fun x => discreteHomEquiv.symm fun _ => PUnit.unit
              naturality := fun x y f => by
                refine discreteHomEquiv.injective ?_
                funext c
                rfl }, fun x => ?_⟩
    refine IsWeakEquivalence.of_comp_right
      ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_
    exact (congrArg IsWeakEquivalence (toUnit_unique _ (toUnit _))).mpr
      (underlyingEm.isWeakEquivalence_toUnit_obj hC.1 _ i (hz x.unop))

/-- The `E_m`-monoidal structure underlying a symmetric monoidal `k`-uple simplicial space is
`j`-connected for `j < m`. -/
theorem underlyingEm.isJConnected (hC : IsSymmetricMonoidal C) {j : ℕ} (hj : j < m) :
    IsJConnected j (underlyingEm m C) := fun i hi K => by
  obtain ⟨i, rfl⟩ : ∃ a : Fin m, Fin.castAdd k a = i := ⟨⟨i, by omega⟩, rfl⟩
  refine underlyingEm.isWeakEquivalence_toUnit_obj hC _ i ?_
  rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl]

/-- The `E_m`-monoidal structure underlying a symmetric monoidal complete `k`-fold Segal space `C`
is an `m`-monoidal complete `k`-fold Segal space in delooped form. -/
theorem underlyingEm.isKMonoidal (m : ℕ) (hC : IsSymmetricMonoidalComplete C) :
    IsKMonoidal m 0 (underlyingEm m C) :=
  ⟨(Nat.zero_add m).symm ▸ underlyingEm.isHybrid m hC,
    fun _ hj => underlyingEm.isJConnected hC.1 (by omega)⟩

end HigherCat
