import Canon.Lemmas.Links2.Paragroup.StringTrace
import Canon.Lemmas.Ostrik.Existence.GraphTrace
import Canon.Published2.Paragroup.JonesAlgebra

/-!
# The endofunctor of a graph and string algebras

The proofs about the module categories of a graph use the endofunctor of families of vector spaces
that sums over the neighbours of a vertex, and the endomorphisms of its powers. For every vertex `v`
these endomorphisms act on the official string algebra of the paths from `v`, on the bipartite
double of the graph. There the weighted trace of the proofs becomes the official trace, the cap
followed by the cup becomes a multiple of the official Jones projection, and the algebra that these
generate becomes the official one.

## Main results

* `toLevel`, `toLevel_whiskerRight`: the endomorphisms as elements of the levels.
* `weightTrace_eq_sum_levelTrace`: the trace.
* `toLevel_cupCap`: the Jones projections.
* `map_cupCapAlgebra`: the algebra that they generate.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl TensorCat.Ostrik.GraphModule
open Published2.Paragroup

noncomputable section

namespace Published2.Links.GraphModule

attribute [local instance] endofunctorMonoidalCategory

variable {I : Type} (Gr : SimpleGraph I) [DecidableRel Gr.Adj]

/-- The bipartite double of a graph: two copies of every vertex, one on each side. -/
def double : BipartiteMultigraph (I × Bool) where
  adj x y := if Gr.Adj x.1 y.1 ∧ x.2 = !y.2 then 1 else 0
  adj_comm x y := if_congr (and_congr (Gr.adj_comm _ _)
    (by cases x.2 <;> cases y.2 <;> simp)) rfl rfl
  side := Prod.snd
  side_ne x y h := by
    rw [(ite_ne_right_iff.1 h).1.2]
    cases y.2 <;> simp

/-- The edges at a vertex of the double are the neighbours in the graph. -/
def edgeEquiv (x : I × Bool) : EdgeTo (double Gr) x ≃ {u // Gr.Adj u x.1} where
  toFun e := ⟨e.source.1, (ite_ne_right_iff.1 e.index.pos.ne').1.1⟩
  invFun u := ⟨(u.1, !x.2), ⟨0, by simp [double, u.2]⟩⟩
  left_inv := by
    rintro ⟨⟨u, b⟩, i⟩
    obtain ⟨h, rfl⟩ := (ite_ne_right_iff.1 i.pos.ne').1
    have : Subsingleton (Fin ((double Gr).adj (u, !x.2) x)) := by
      rw [show (double Gr).adj (u, !x.2) x = 1 from if_pos ⟨h, rfl⟩]
      infer_instance
    exact congrArg (EdgeTo.mk _) (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The edges lead from one side to the other. -/
theorem source_snd {x : I × Bool} (e : EdgeTo (double Gr) x) : e.source.2 = !x.2 :=
  (ite_ne_right_iff.1 e.index.pos.ne').1.2

variable [Fintype I] [DecidableEq I] {μ : I → ℝ} {d : ℝ} (hμ : ∀ w, 0 < μ w) (h0 : 0 < d)
  (hd : ∀ u, ∑ w : {w // Gr.Adj w u}, μ w.1 = d * μ u)

/-- The double, joined to `⋆` by one edge that leads to the first copy of the vertex `v`. -/
def stringGraph (v : I) : StringGraph (I × Bool) where
  graph := double Gr
  finite_edge x := .of_equiv _ (edgeEquiv Gr x).symm
  weight x := μ x.1
  weight_pos x := hμ x.1
  eigenvalue := d
  eigenvalue_pos := h0
  sum_weight x := by
    rw [← finsum_comp_equiv (edgeEquiv Gr x).symm, finsum_eq_sum_of_fintype]
    exact hd x.1
  Start x := PLift (x = (v, false))
  finite_start := inferInstance
  nonempty_start := ⟨_, ⟨rfl⟩⟩

variable {v : I}

omit [DecidableEq I] in
/-- A path of length `m` ends on the side given by the parity of `m`. -/
theorem side_eq : ∀ {m : ℕ} {x : I × Bool}, (stringGraph Gr hμ h0 hd v).Path m x → x.2 = m.bodd
  | 0, _, .start s => congrArg Prod.snd s.down
  | m + 1, x, .snoc e p => by
    have := source_snd Gr e
    rw [side_eq p] at this
    rw [Nat.bodd_succ, this, Bool.not_not]

/-- The paths in the double are the walks in the graph. -/
def pathEquiv : ∀ (m : ℕ) (x : I × Bool), x.2 = m.bodd →
    ((stringGraph Gr hμ h0 hd v).Path m x ≃ Walk Gr m v x.1)
  | 0, x, h => ⟨fun | .start s => ⟨(), congrArg Prod.fst s.down⟩,
      fun w => .start ⟨Prod.ext w.2 h⟩, fun | .start _ => rfl, fun _ => rfl⟩
  | m + 1, x, h => ((stringGraph Gr hμ h0 hd v).pathSuccEquiv m x).trans
      (Equiv.sigmaCongr (edgeEquiv Gr x) fun e => pathEquiv m e.source (by
        rw [source_snd Gr e, h, Nat.bodd_succ, Bool.not_not]))

/-- The sign of a number, `1` for zero. -/
def turn (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

theorem turn_mul_self (r : ℝ) : turn r * turn r = 1 := by
  rw [turn]
  split_ifs <;> norm_num

variable (c : I → I → ℝ)

/-- The sign of a path: the product of the signs of the numbers `c` at the steps from the first side
to the second. -/
def pathSign : ∀ {m : ℕ} {x : I × Bool}, (stringGraph Gr hμ h0 hd v).Path m x → ℝ
  | 0, _, .start _ => 1
  | _ + 1, x, .snoc e p => pathSign p * if x.2 then turn (c e.source.1 x.1) else 1

omit [DecidableEq I] in
theorem pathSign_mul_self : ∀ {m : ℕ} {x : I × Bool} (p : (stringGraph Gr hμ h0 hd v).Path m x),
    pathSign Gr hμ h0 hd c p * pathSign Gr hμ h0 hd c p = 1
  | 0, _, .start _ => one_mul 1
  | _ + 1, x, .snoc e p => by
    rw [pathSign, mul_mul_mul_comm, pathSign_mul_self p, one_mul]
    split_ifs
    exacts [turn_mul_self _, one_mul 1]

/-- The endomorphisms of a power of the endofunctor, as elements of a level of the string algebra:
the matrices of their components, with the signs of the paths. -/
def toLevel (m : ℕ) :
    End (lpow (graphEndo Gr) m) →ₐ[ℂ] (stringGraph Gr hμ h0 hd v).Level m :=
  AlgHom.ofLinearMap
    { toFun T x := Matrix.of fun p q =>
        (pathSign Gr hμ h0 hd c p * pathSign Gr hμ h0 hd c q : ℝ) * componentMatrix Gr m v x.1 T
          (pathEquiv Gr hμ h0 hd m x (side_eq Gr hμ h0 hd p) p)
          (pathEquiv Gr hμ h0 hd m x (side_eq Gr hμ h0 hd p) q)
      map_add' T T' := by
        ext x p q
        simp [mul_add]
      map_smul' r T := by
        ext x p q
        simp [mul_left_comm] }
    (by
      ext x p q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, Matrix.of_apply, Pi.one_apply,
        Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
      split_ifs with h
      · rw [h, pathSign_mul_self, Complex.ofReal_one, one_mul]
      · rw [mul_zero])
    fun T T' => by
      ext x p q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Matrix.of_apply, Pi.mul_apply,
        Matrix.mul_apply]
      rw [← Equiv.sum_comp (pathEquiv Gr hμ h0 hd m x (side_eq Gr hμ h0 hd p)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, mul_mul_mul_comm, mul_comm (pathSign _ _ _ _ c r),
        mul_mul_mul_comm, pathSign_mul_self, mul_one]

theorem toLevel_apply {m : ℕ} (T : End (lpow (graphEndo Gr) m)) {x : I × Bool}
    (p q : (stringGraph Gr hμ h0 hd v).Path m x) : toLevel Gr hμ h0 hd c m T x p q =
      (pathSign Gr hμ h0 hd c p * pathSign Gr hμ h0 hd c q : ℝ) * componentMatrix Gr m v x.1 T
        (pathEquiv Gr hμ h0 hd m x (side_eq Gr hμ h0 hd p) p)
        (pathEquiv Gr hμ h0 hd m x (side_eq Gr hμ h0 hd p) q) :=
  rfl

/-- All paths of one length in the double are all walks of this length in the graph. -/
def sigmaEquiv (m : ℕ) :
    (Σ x, (stringGraph Gr hμ h0 hd v).Path m x) ≃ Σ w, Walk Gr m v w where
  toFun p := ⟨p.1.1, pathEquiv Gr hμ h0 hd m p.1 (side_eq Gr hμ h0 hd p.2) p.2⟩
  invFun q := ⟨(q.1, m.bodd), (pathEquiv Gr hμ h0 hd m (q.1, m.bodd) rfl).symm q.2⟩
  left_inv := by
    rintro ⟨⟨w, b⟩, p⟩
    obtain rfl : b = m.bodd := side_eq Gr hμ h0 hd p
    simp
  right_inv q := by simp

/-- For positive weights with the Perron–Frobenius condition, the weighted trace that the proofs use
is the sum over all vertices `v` of the graph of the official traces of the string algebras of the
paths from `v`, each of them multiplied by its value `d ^ m * μ v` at one. -/
theorem weightTrace_eq_sum_levelTrace (m : ℕ) (T : End (lpow (graphEndo Gr) m)) :
    weightTrace Gr μ m T = ∑ v, (d ^ m * μ v : ℝ) *
      (stringGraph Gr hμ h0 hd v).levelTrace m (toLevel Gr hμ h0 hd c m T) := by
  rw [weightTrace_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∑ᶠ s : Σ x, (stringGraph Gr hμ h0 hd v).Start x,
      (stringGraph Gr hμ h0 hd v).weight s.1 = μ v :=
    finsum_eq_single _ (⟨(v, false), ⟨rfl⟩⟩ : Σ x, (stringGraph Gr hμ h0 hd v).Start x)
      fun s hs => absurd (by obtain ⟨_, ⟨rfl⟩⟩ := s; rfl) hs
  have h2 : ((d ^ m * μ v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos (pow_pos h0 m) (hμ v)).ne'
  simp only [StringGraph.levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1]
  refine Eq.trans ?_ (mul_div_cancel₀ _ h2).symm
  rw [← finsum_comp_equiv (sigmaEquiv Gr hμ h0 hd m).symm, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (fibreBasis Gr m v w), Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => congrArg (_ * ·) ?_
  have h3 := toLevel_apply Gr hμ h0 hd c T
    ((pathEquiv Gr hμ h0 hd m (w, m.bodd) rfl).symm q)
    ((pathEquiv Gr hμ h0 hd m (w, m.bodd) rfl).symm q)
  rw [pathSign_mul_self, Complex.ofReal_one, one_mul, Equiv.apply_symm_apply] at h3
  exact h3.symm

theorem componentMatrix_whiskerRight {m : ℕ} (T : End (lpow (graphEndo Gr) m)) {v w : I}
    (u : {u // Gr.Adj u w}) (a a' : Walk Gr m v u.1) :
    componentMatrix Gr (m + 1) v w (T ▷ graphEndo Gr) ⟨u, a⟩ ⟨u, a'⟩ =
      componentMatrix Gr m v u.1 T a a' := by
  refine (componentMatrix_apply Gr (m := m + 1) (T ▷ graphEndo Gr) v w ⟨u, a⟩ ⟨u, a'⟩).trans ?_
  change (Pi.basis fun u : {u // Gr.Adj u w} => fibreBasis Gr m v u.1).repr
    (fun z => component Gr m v z.1 T ((Pi.basis fun u : {u // Gr.Adj u w} => fibreBasis Gr m v u.1)
      ⟨u, a'⟩ z)) ⟨u, a⟩ = _
  rw [Pi.basis_repr, Pi.basis_apply, Pi.single_eq_same, componentMatrix_apply]

theorem componentMatrix_whiskerRight_of_ne {m : ℕ} (T : End (lpow (graphEndo Gr) m)) {v w : I}
    {u u' : {u // Gr.Adj u w}} (h : u ≠ u') (a : Walk Gr m v u.1) (a' : Walk Gr m v u'.1) :
    componentMatrix Gr (m + 1) v w (T ▷ graphEndo Gr) ⟨u, a⟩ ⟨u', a'⟩ = 0 := by
  refine (componentMatrix_apply Gr (m := m + 1) (T ▷ graphEndo Gr) v w ⟨u, a⟩ ⟨u', a'⟩).trans ?_
  change (Pi.basis fun u : {u // Gr.Adj u w} => fibreBasis Gr m v u.1).repr
    (fun z => component Gr m v z.1 T ((Pi.basis fun u : {u // Gr.Adj u w} => fibreBasis Gr m v u.1)
      ⟨u', a'⟩ z)) ⟨u, a⟩ = _
  rw [Pi.basis_repr, Pi.basis_apply, Pi.single_eq_of_ne h, map_zero, map_zero]
  rfl

/-- An endomorphism tensored with the endofunctor is its image in the next level. -/
theorem toLevel_whiskerRight {m : ℕ} (T : End (lpow (graphEndo Gr) m)) :
    toLevel Gr hμ h0 hd c (v := v) (m + 1) (T ▷ graphEndo Gr) =
      (stringGraph Gr hμ h0 hd v).incl m (toLevel Gr hμ h0 hd c m T) := by
  ext x p q
  refine (toLevel_apply Gr hμ h0 hd c (m := m + 1) (T ▷ graphEndo Gr) p q).trans ?_
  cases p with | snoc e p
  cases q with | snoc f q
  obtain rfl | h := eq_or_ne e f
  · rw [StringGraph.incl_apply, toLevel_apply]
    refine congrArg₂ (· * ·) ?_ (componentMatrix_whiskerRight Gr T (edgeEquiv Gr x e) _ _)
    rw [pathSign, pathSign, mul_mul_mul_comm]
    split_ifs
    · rw [turn_mul_self, mul_one]
    · rw [mul_one, mul_one]
  · rw [StringGraph.incl_apply_of_ne _ h]
    exact mul_eq_zero_of_right _
      (componentMatrix_whiskerRight_of_ne Gr T ((edgeEquiv Gr x).injective.ne h) _ _)

section Matrices

variable {κ : I → Type} [∀ u, Fintype (κ u)] [∀ u, DecidableEq (κ u)] {V : I → Type}
  [∀ u, AddCommGroup (V u)] [∀ u, Module ℂ (V u)] (b : ∀ u, Module.Basis (κ u) ℂ (V u)) (w : I)

/-- The basis of a space of walks with two more steps. -/
abbrev twoSteps : Module.Basis (Σ u : {u // Gr.Adj u w}, Σ z : {z // Gr.Adj z u.1}, κ z.1) ℂ
    (∀ u : {u // Gr.Adj u w}, ∀ z : {z // Gr.Adj z u.1}, V z.1) :=
  Pi.basis fun _ => Pi.basis fun z => b z.1

/-- The matrix of the cup. -/
def cupMatrix :
    Matrix (Σ u : {u // Gr.Adj u w}, Σ z : {z // Gr.Adj z u.1}, κ z.1) (κ w) ℂ :=
  Matrix.of fun a r => ∑ u : {u // Gr.Adj u w},
    if a = ⟨u, ⟨⟨w, u.2.symm⟩, r⟩⟩ then (c w u : ℂ) else 0

theorem toMatrix_cupMap :
    LinearMap.toMatrix (b w) (twoSteps Gr b w) (cupMap Gr c V w) = cupMatrix Gr c w := by
  ext ⟨u, z, p⟩ r
  rw [cupMatrix, Matrix.of_apply, Finset.sum_eq_single u (fun u' _ hu => if_neg fun h =>
      hu (congrArg Sigma.fst h).symm) fun h => absurd (Finset.mem_univ _) h]
  simp only [LinearMap.toMatrix_apply, twoSteps, Pi.basis_repr, cupMap, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.single_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  obtain rfl | hz := eq_or_ne z ⟨w, u.2.symm⟩
  · rw [Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  · rw [Pi.single_eq_of_ne hz, map_zero]
    split_ifs with h
    · exact absurd (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1 hz
    · exact mul_zero _

theorem toMatrix_capMap :
    LinearMap.toMatrix (twoSteps Gr b w) (b w) (capMap Gr c V w) =
      -(cupMatrix Gr c w).transpose := by
  ext r ⟨u, z, p⟩
  rw [Matrix.neg_apply, Matrix.transpose_apply, cupMatrix, Matrix.of_apply,
    Finset.sum_eq_single u (fun u' _ hu => if_neg fun h => hu (congrArg Sigma.fst h).symm)
      fun h => absurd (Finset.mem_univ _) h]
  simp only [LinearMap.toMatrix_apply, twoSteps, Pi.basis_apply, capMap, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.sum_eq_single u
    (fun u' _ hu => by rw [Pi.single_eq_of_ne hu, Pi.zero_apply, smul_zero])
    fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  obtain rfl | hz := eq_or_ne z ⟨w, u.2.symm⟩
  · rw [Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    split_ifs <;> simp
  · rw [Pi.single_eq_of_ne hz.symm, map_zero]
    split_ifs with h
    · exact absurd (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1 hz
    · simp

theorem toMatrix_cupMap_capMap :
    LinearMap.toMatrix (twoSteps Gr b w) (twoSteps Gr b w) (cupMap Gr c V w ∘ₗ capMap Gr c V w) =
      -(cupMatrix Gr c w * (cupMatrix (κ := κ) Gr c w).transpose) := by
  rw [← Matrix.mul_neg, ← toMatrix_capMap Gr c b, ← toMatrix_cupMap Gr c b,
    ← LinearMap.toMatrix_comp]

end Matrices

theorem componentMatrix_lastTwo {m : ℕ} {v w : I} (a a' : Walk Gr (m + 2) v w) :
    componentMatrix Gr (m + 2) v w (lastTwo (cupCap Gr c) (lpow (graphEndo Gr) m)) a a' =
      -∑ r : Walk Gr m v w, cupMatrix Gr c w a r * cupMatrix Gr c w a' r :=
  congrFun (congrFun (toMatrix_cupMap_capMap Gr c (fibreBasis Gr m v) w) a) a'

theorem turn_mul (r : ℝ) : turn r * r = |r| := by
  rw [turn]
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul]

theorem turn_mul_of_mul_eq_neg_one {r s : ℝ} (h : r * s = -1) : turn s * r = -|r| := by
  rw [turn]
  split_ifs with hs
  · rw [abs_of_neg (by nlinarith), one_mul, neg_neg]
  · rw [abs_of_pos (by nlinarith), neg_one_mul]

variable {c} (hc : ∀ w u, Gr.Adj u w → c w u * c u w = -1)

omit [DecidableEq I] in
include hc in
theorem pathSign_detour {m : ℕ} {x : I × Bool} (r : (stringGraph Gr hμ h0 hd v).Path m x)
    (e : EdgeTo (double Gr) x) :
    pathSign Gr hμ h0 hd c (r.detour e) * c x.1 e.source.1 =
      (if x.2 then -1 else 1) * pathSign Gr hμ h0 hd c r * |c x.1 e.source.1| := by
  have he := source_snd Gr e
  have h : pathSign Gr hμ h0 hd c (r.detour e) = pathSign Gr hμ h0 hd c r *
      (if e.source.2 then turn (c x.1 e.source.1) else 1) *
        if x.2 then turn (c e.source.1 x.1) else 1 := rfl
  rw [h]
  cases hx : x.2
  · rw [hx, Bool.not_false] at he
    rw [if_pos he, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_one, one_mul,
      mul_assoc]
    exact congrArg _ (turn_mul _)
  · rw [hx, Bool.not_true] at he
    rw [he, if_neg Bool.false_ne_true, if_pos rfl, if_pos rfl, mul_one, mul_assoc,
      turn_mul_of_mul_eq_neg_one (show c x.1 e.source.1 * c e.source.1 x.1 = -1 from
        hc _ _ (edgeEquiv Gr x e).2)]
    ring

variable (hcμ : ∀ w u, Gr.Adj u w → μ w * c w u ^ 2 = μ u)

include hc hcμ in
theorem pathSign_mul_cupMatrix {m : ℕ} {x : I × Bool} (h : x.2 = m.bodd) (h' : x.2 = (m + 2).bodd)
    (p : (stringGraph Gr hμ h0 hd v).Path (m + 2) x) (r : (stringGraph Gr hμ h0 hd v).Path m x) :
    pathSign Gr hμ h0 hd c p * cupMatrix Gr c x.1 (pathEquiv Gr hμ h0 hd (m + 2) x h' p)
        (pathEquiv Gr hμ h0 hd m x h r) =
      ((if x.2 then -1 else 1) * pathSign Gr hμ h0 hd c r * √d : ℝ) *
        (stringGraph Gr hμ h0 hd v).cup m x p r := by
  let f : {u // Gr.Adj u x.1} ≃ EdgeTo (stringGraph Gr hμ h0 hd v).graph x := (edgeEquiv Gr x).symm
  have hC : cupMatrix Gr c x.1 (pathEquiv Gr hμ h0 hd (m + 2) x h' p)
      (pathEquiv Gr hμ h0 hd m x h r) = ∑ e : EdgeTo (stringGraph Gr hμ h0 hd v).graph x,
        if p = r.detour e then (c x.1 e.source.1 : ℂ) else 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (Equiv.sum_comp f _)
    exact ite_congr (propext ((pathEquiv Gr hμ h0 hd (m + 2) x h').apply_eq_iff_eq
      (y := r.detour (f u)))) (fun _ => rfl) fun _ => rfl
  rw [hC, StringGraph.cup, Matrix.of_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hp : p = r.detour e
  · have h1 : √(μ e.source.1) = √(μ x.1) * |c x.1 e.source.1| := by
      rw [← hcμ x.1 e.source.1 (edgeEquiv Gr x e).2, Real.sqrt_mul (hμ _).le, Real.sqrt_sq_eq_abs]
    have h2 : √(μ e.source.1) / √(d * μ x.1) = |c x.1 e.source.1| / √d := by
      rw [h1, Real.sqrt_mul h0.le, mul_comm √d, mul_div_mul_left _ _ (Real.sqrt_pos.2 (hμ _)).ne']
    rw [if_pos hp, if_pos hp, hp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    refine congrArg _ ((pathSign_detour Gr hμ h0 hd hc r e).trans ?_)
    refine Eq.trans ?_ (congrArg (_ * ·) h2).symm
    rw [mul_assoc (_ * _), mul_div_cancel₀ _ (Real.sqrt_pos.2 h0).ne']
  · rw [if_neg hp, if_neg hp, mul_zero, mul_zero]

include hc hcμ in
/-- Let the weights satisfy the Perron–Frobenius condition with the eigenvalue `d`, and let the
numbers `c` give the pairing of the endofunctor with itself that belongs to the weights. Then the
cap followed by the cup, on the last two steps of the walks, is `-d` times the official Jones
projection. -/
theorem toLevel_cupCap (m : ℕ) :
    toLevel Gr hμ h0 hd c (m + 2) (lastTwo (cupCap Gr c) (lpow (graphEndo Gr) m)) =
      -(d : ℂ) • (stringGraph Gr hμ h0 hd v).jonesProj m := by
  ext x p q
  have h' := side_eq Gr hμ h0 hd p
  have h : x.2 = m.bodd := by rw [h', Nat.bodd_succ, Nat.bodd_succ, Bool.not_not]
  have hr (r : (stringGraph Gr hμ h0 hd v).Path m x) : starRingEnd ℂ
      ((stringGraph Gr hμ h0 hd v).cup m x q r) = (stringGraph Gr hμ h0 hd v).cup m x q r := by
    simp only [StringGraph.cup, Matrix.of_apply, map_sum]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [toLevel_apply, componentMatrix_lastTwo, mul_neg, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, neg_mul, neg_inj, StringGraph.jonesProj_eq, Matrix.mul_apply,
    ← Equiv.sum_comp (pathEquiv Gr hμ h0 hd m x h), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_mul, mul_mul_mul_comm,
    pathSign_mul_cupMatrix Gr hμ h0 hd hc hcμ h h', pathSign_mul_cupMatrix Gr hμ h0 hd hc hcμ h h',
    Matrix.conjTranspose_apply, RCLike.star_def, hr, mul_mul_mul_comm, ← Complex.ofReal_mul]
  refine congrArg (fun s : ℝ => (s : ℂ) * _) ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt h0.le, mul_mul_mul_comm, pathSign_mul_self]
  split_ifs <;> norm_num

include hc hcμ in
/-- The cap followed by the cup on the steps `i + 1` and `i + 2` of the walks is `-d` times the
`i`-th official Jones projection. -/
theorem toLevel_ePlace : ∀ {m i : ℕ} (h : i + 2 ≤ m),
    toLevel Gr hμ h0 hd c m (ePlace (cupCap Gr c) m i) =
      -(d : ℂ) • (stringGraph Gr hμ h0 hd v).inclOfLE h ((stringGraph Gr hμ h0 hd v).jonesProj i)
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | m + 2, i, h => by
    rw [ePlace]
    obtain rfl | hi := eq_or_ne i m
    · rw [if_pos rfl, toLevel_cupCap Gr hμ h0 hd hc hcμ, StringGraph.inclOfLE_self]
      rfl
    · have h' : i + 2 ≤ m + 1 := by omega
      rw [if_neg hi, toLevel_whiskerRight, toLevel_ePlace h', map_smul,
        StringGraph.inclOfLE_succ _ h']
      rfl

include hc hcμ in
/-- In the same situation the algebra generated by the caps followed by cups becomes the official
algebra generated by the Jones projections. -/
theorem map_cupCapAlgebra (m : ℕ) : (cupCapAlgebra Gr c m).map (toLevel Gr hμ h0 hd c m) =
    (stringGraph Gr hμ h0 hd v).jonesAlgebra m := by
  rw [cupCapAlgebra, AlgHom.map_adjoin, StringGraph.jonesAlgebra]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨_, ⟨i, h, rfl⟩, rfl⟩
    rw [toLevel_ePlace Gr hμ h0 hd hc hcμ h]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨i, h, rfl⟩
  · rintro _ ⟨i, h, rfl⟩
    rw [← inv_smul_smul₀ (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 h0.ne'))
      ((stringGraph Gr hμ h0 hd v).inclOfLE h _)]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨_, ⟨i, h, rfl⟩, toLevel_ePlace Gr hμ h0 hd hc hcμ h⟩

end Published2.Links.GraphModule
