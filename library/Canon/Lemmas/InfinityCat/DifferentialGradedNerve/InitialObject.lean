import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone

/-!
# Objects without morphisms out of them

An object of a differential graded category whose complexes of morphisms to all objects vanish is
strongly initial in every full subcategory of the nerve that contains it: a simplex with it as
first vertex is determined by its last face.

## Main results

* `InfinityCat.DGNerve.isStronglyInitial_of_subsingleton_hom`
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {n : ℕ} {T : C}

/-- The predecessor of a vertex, the first vertex kept. -/
def predVertex (w : Fin (n + 2)) : Fin (n + 1) :=
  Fin.cases 0 id w

/-- The values of a simplex with a new first vertex, on tuples from the old vertices. -/
def consValue (y : Simplex k C n) (m : ℕ) (i j : Fin (n + 2)) (c : Fin m → Fin (n + 2)) :
    (hom (k := k) ((Fin.cons T y.obj : Fin (n + 2) → C) i)
      ((Fin.cons T y.obj : Fin (n + 2) → C) j)).X (m : ℤ) :=
  Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => y.rawValue m i' j' (predVertex ∘ c)) j) i

/-- A tuple above a vertex other than the first comes from the other vertices. -/
theorem exists_eq_succ {m : ℕ} {i' : Fin (n + 1)} {j : Fin (n + 2)}
    {c : Fin m → Fin (n + 2)} (h : IsChain i'.succ j c) :
    ∃ (j' : Fin (n + 1)) (c' : Fin m → Fin (n + 1)),
      j = j'.succ ∧ c = Fin.succ ∘ c' ∧ IsChain i' j' c' := by
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 ((Fin.succ_pos i').trans_le h.le).ne'
  choose c' hc using fun t => Fin.exists_succ_eq.2 ((Fin.succ_pos i').trans_le (h.left_le t)).ne'
  obtain rfl : c = Fin.succ ∘ c' := funext fun t => (hc t).symm
  exact ⟨j', c', rfl, rfl, Fin.succ_le_succ_iff.1 h.le,
    fun _ _ hab => Fin.succ_le_succ_iff.1 (h.mono hab),
    fun t => Fin.succ_le_succ_iff.1 (h.left_le t), fun t => Fin.succ_le_succ_iff.1 (h.le_right t)⟩

/-- **A simplex extends by a first vertex without morphisms out of it.** -/
theorem exists_cons (hT : ∀ (V : C) (p : ℤ), Subsingleton ((hom (k := k) T V).X p))
    (y : Simplex k C n) : ∃ x : Simplex k C (n + 1), x.obj 0 = T ∧
      x.map (Fin.succOrderEmb _).toOrderHom = y := by
  let X : Fin (n + 2) → C := Fin.cons T y.obj
  have key : ∀ (i' j' : Fin (n + 1)) (m : ℕ) (c' : Fin m → Fin (n + 1)), IsChain i' j' c' →
      consValue (T := T) y m i'.succ j'.succ (Fin.succ ∘ c') = y.rawValue m i' j' c' :=
    fun i' j' m c' _ => rfl
  let x : Simplex k C (n + 1) :=
    { obj := X
      f := fun m i j c _ => consValue y m i j c
      f_self := fun i c h => by
        induction i using Fin.cases with
        | zero => exact (hT T 0).elim _ _
        | succ i =>
          obtain ⟨j', c', e, rfl, hc'⟩ := exists_eq_succ h
          obtain rfl := Fin.succ_injective _ e
          exact ((key _ _ _ c' hc').trans (y.rawValue_eq hc')).trans (y.f_self _ _ hc')
      f_eq_zero := fun m i j c h hn => by
        induction i using Fin.cases with
        | zero => exact (hT _ _).elim _ _
        | succ i =>
          obtain ⟨j', c', rfl, rfl, hc'⟩ := exists_eq_succ h
          refine ((key _ _ _ c' hc').trans (y.rawValue_eq hc')).trans
            (y.f_eq_zero _ _ _ _ hc' fun hs => hn ?_)
          exact ⟨Fin.succ_lt_succ_iff.2 hs.lt, (Fin.strictMono_succ).comp hs.strictMono,
            fun t => Fin.succ_lt_succ_iff.2 (hs.left_lt t),
            fun t => Fin.succ_lt_succ_iff.2 (hs.lt_right t)⟩
      d_f_zero := fun i j c h _ => by
        induction i using Fin.cases with
        | zero => exact (hT _ _).elim _ _
        | succ i =>
          obtain ⟨j', c', rfl, rfl, hc'⟩ := exists_eq_succ h
          exact y.boundaryEq_rawValue hc'
      d_f_succ := fun m i j c h _ => by
        induction i using Fin.cases with
        | zero => exact (hT _ _).elim _ _
        | succ i =>
          obtain ⟨j', c', rfl, rfl, hc'⟩ := exists_eq_succ h
          exact y.boundaryEq_rawValue hc' }
  refine ⟨x, rfl, Simplex.ext_rawValue rfl fun m i j c h => heq_of_eq ?_⟩
  exact (Simplex.rawValue_eq _ h).trans (key i j m c h)

/-- Simplices with first vertex without morphisms out of it are determined by the last face. -/
theorem eq_of_face_zero (hT : ∀ (V : C) (p : ℤ), Subsingleton ((hom (k := k) T V).X p))
    {x x' : Simplex k C (n + 1)} (h : x.obj 0 = T) (h' : x'.obj 0 = T)
    (e : x.map (Fin.succOrderEmb _).toOrderHom = x'.map (Fin.succOrderEmb _).toOrderHom) :
    x = x' := by
  have hobj : x.obj = x'.obj := funext (Fin.cases (h.trans h'.symm) fun i =>
    congrFun (congrArg Simplex.obj e) i)
  refine Simplex.ext_rawValue hobj fun m i j c hc => ?_
  induction i using Fin.cases with
  | zero =>
    have hsub : ∀ {a b V V' : C}, a = T → b = T → V = V' →
        ∀ (p : ℤ) (s : (hom (k := k) a V).X p) (s' : (hom (k := k) b V').X p), HEq s s' := by
      intro a b V V' ha hb hV p s s'
      subst ha hb hV
      exact heq_of_eq ((hT _ _).elim _ _)
    exact hsub h h' (congrFun hobj j) _ _ _
  | succ i =>
    obtain ⟨j', c', rfl, rfl, hc'⟩ := exists_eq_succ hc
    exact (heq_of_eq (rawValue_map x _ hc').symm).trans ((rawValue_heq e rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_map x' _ hc')))

/-- The restriction to the last face. -/
theorem map_δ_zero (x : Simplex k C (n + 1)) :
    x.map (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom =
      x.map (Fin.succOrderEmb _).toOrderHom :=
  congrArg x.map (OrderHom.ext _ _ (funext fun w => Fin.zero_succAbove w))

/-- **An object without morphisms out of it is strongly initial.** -/
theorem isStronglyInitial_of_subsingleton_hom {P : Set C}
    (hT : ∀ (V : C) (p : ℤ), Subsingleton ((hom (k := k) T V).X p))
    {v : (fullSubcomplex (dgNerve k C) {x | Simplex.obj x 0 ∈ P} : SSet.{max u v}) _⦋0⦌}
    (hv : Simplex.obj v.1 0 = T) : IsStronglyInitial v := by
  intro n σ hσ
  let Y : SSet.{max u v} := fullSubcomplex (dgNerve k C) {x | Simplex.obj x 0 ∈ P}
  let face : Fin (n + 2) → Y _⦋n⦌ := fun i => SSet.yonedaEquiv (boundary.ι i ≫ σ)
  have hvert : ∀ (i : Fin (n + 2)) (w : Fin (n + 1)), Simplex.obj (face i).1 w =
      Simplex.obj (σ.app _ (boundaryVertex n (i.succAbove w))).1 0 := fun i w => by
    show Simplex.obj (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ w).op (face i)).1 0 = _
    refine congrArg (fun x => Simplex.obj (Subtype.val x) 0) ?_
    simp only [face]
    rw [SSet.yonedaEquiv_comp, ← NatTrans.naturality_apply σ]
    refine congrArg (σ.app (op ⦋0⦌)) (Subtype.ext ?_)
    exact SSet.stdSimplex.ext _ _ fun r => rfl
  obtain ⟨x, hx₀, hx⟩ := exists_cons hT (face 0).1
  have hmem : x ∈ (fullSubcomplex (dgNerve k C) {x | Simplex.obj x 0 ∈ P}).obj (op ⦋n + 1⦌) := by
    intro f
    show x.obj (f.toOrderHom 0) ∈ P
    generalize f.toOrderHom 0 = w
    induction w using Fin.cases with
    | zero => exact hx₀ ▸ hv ▸ v.2 (𝟙 _)
    | succ w =>
      rw [show x.obj w.succ = Simplex.obj (face 0).1 w from congrFun (congrArg Simplex.obj hx) w]
      exact (face 0).2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ w)
  refine ⟨SSet.yonedaEquiv.symm (⟨x, hmem⟩ : Y _⦋n + 1⦌),
    (boundary_ι_comp_eq_iff σ _).2 fun i => ?_⟩
  refine (congrArg (Y.δ i) (Equiv.apply_symm_apply _ _)).trans (Subtype.ext ?_)
  induction i using Fin.cases with
  | zero => exact (map_δ_zero x).trans hx
  | succ i =>
    show x.map (SimplexCategory.δ i.succ).toOrderHom = (face i.succ).1
    obtain _ | n := n
    · refine Simplex.ext_rawValue (funext fun w => ?_) fun m a b c hc => ?_
      · obtain rfl := Fin.fin_one_eq_zero w
        refine hx₀.trans ?_
        rw [hvert i.succ 0, Fin.succ_succAbove_zero, hσ, hv]
      · obtain rfl := Fin.fin_one_eq_zero a
        obtain rfl := Fin.fin_one_eq_zero b
        refine (heq_of_eq (rawValue_eq _ hc)).trans (HEq.trans ?_
          (heq_of_eq (rawValue_eq _ hc).symm))
        have h₀ : Simplex.obj (face i.succ).1 0 = T := by
          rw [hvert i.succ 0, Fin.succ_succAbove_zero, hσ, hv]
        have hsub : ∀ {p q : C}, p = T → q = T → ∀ (s : (hom (k := k) p p).X (m : ℤ))
            (s' : (hom (k := k) q q).X (m : ℤ)), HEq s s' := by
          intro p q hp hq s s'
          subst hp hq
          exact heq_of_eq ((hT _ _).elim _ _)
        exact hsub hx₀ h₀ _ _
    refine eq_of_face_zero hT ((congrArg x.obj (Fin.succ_succAbove_zero i)).trans hx₀) ?_ ?_
    · rw [hvert i.succ 0, Fin.succ_succAbove_zero, hσ, hv]
    · have hcomm : Y.δ 0 (face i.succ) = Y.δ i (face 0) := by
        show Y.map _ (SSet.yonedaEquiv _) = Y.map _ (SSet.yonedaEquiv _)
        rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, ← Category.assoc,
          ← Category.assoc]
        refine congrArg (fun u => SSet.yonedaEquiv (u ≫ σ)) ?_
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
          boundary.ι_ι]
        exact SSet.stdSimplex.δ_comp_δ (Fin.zero_le i)
      refine Eq.trans ?_ ((congrArg Subtype.val hcomm).symm.trans (map_δ_zero (face i.succ).1))
      show (x.map _).map _ = Simplex.map (face 0).1 _
      rw [← hx]
      change x.map ((SimplexCategory.δ i.succ).toOrderHom.comp
        (Fin.succOrderEmb (n + 1)).toOrderHom) =
          x.map ((Fin.succOrderEmb (n + 2)).toOrderHom.comp (SimplexCategory.δ i).toOrderHom)
      exact congrArg x.map (OrderHom.ext _ _ (funext fun w => Fin.succ_succAbove_succ i w))

end InfinityCat.DGNerve
