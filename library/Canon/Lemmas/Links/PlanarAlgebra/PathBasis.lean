/-
Edge bases from a choice of paths.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge
import Canon.Published.PlanarAlgebra.EdgeBasis

/-!
# Edge bases from a choice of paths

In the planar algebra of a finite bipartite graph with one vertex `c` on the side `+`, every choice
of a path from `c` to each vertex gives an edge basis of the graph. The projection at a vertex is
the function of the loop that runs through the path of the vertex and back, and the map of an edge
from `v` to `w` is the function of the loop that runs through the path of `w`, back along the edge
and back along the path of `v`.

## Main definitions

* `Published.PlanarAlgebra.LoopFunction.single`: the function of one loop.
* `Published.PlanarAlgebra.LoopFunction.pathBasis`: the edge basis of a choice of paths.
-/

noncomputable section

namespace Published.PlanarAlgebra

namespace LoopFunction

open ShadedPlanar BipartiteMultigraph PlanarEmbedding DartWalk
open scoped ComplexConjugate

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : BipartiteMultigraph V} [DecidableEq G.Dart]
  {δ : ℝ} {lam : V → ℝ} (hpos : ∀ v, 0 < lam v)
  (heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v)

/-- Joining two loop functions is the action of the first one on the second one. -/
theorem embLoop_join {s : Bool} {k l m j : ℕ} (x : G.Loop (s, k) → ℂ) (y : G.Loop (s, l) → ℂ)
    (hk : j ≤ 2 * k) (hl : j ≤ 2 * l) (hm : k + l = m + j) :
    G.embLoop hpos heig (s, m) (join (G.planarAlgebra lam hpos) j x y hk hl hm) =
      (G.dartGraph hpos heig).starCalculus.act (2 * k - j) j (G.embLoop hpos heig (s, k) x)
        (G.embLoop hpos heig (s, l) y) := by
  set K := (G.dartGraph hpos heig).starCalculus
  rw [join, embLoop_act hpos heig, SliceCalculus.act_apply,
    K.ins_zero_comm (embLoop_mem hpos heig (s, k) x) (embLoop_mem hpos heig (s, l) y)
      ⟨k, two_mul k⟩]
  show K.eval _ (Slice.disc 0 false :: Slice.disc (2 * k) true :: maxes (2 * k - j) j) _ = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  show K.contract _ _ (K.ins (2 * k) (G.embLoop hpos heig (s, l) y)
    (K.ins 0 (G.embLoop hpos heig (s, k) x) (K.unit s))) = _
  rw [K.ins_unit (embLoop_mem hpos heig (s, k) x)]


variable (G) in
/-- The function on rows that is one at the row `L` at the vertex `c`. -/
def rowSingle (c : V) (L : List G.Dart) (s : Bool) : (G.dartGraph hpos heig).Space s :=
  fun v l => if v = c ∧ l = L then 1 else 0

omit [DecidableEq G.Dart] [Fintype V] [DecidableEq V] in
/-- A path backwards. -/
theorem isPath_revWalk {v w : V} {l : List G.Dart} (h : IsPath v l w) :
    IsPath w (revWalk Dart.rev l) v := by
  rw [revWalk, ← List.map_reverse]
  exact h.reverse

/-- The function of a loop lives on the loops of the same length. -/
theorem rowSingle_mem {c : V} {s : Bool} (hc : G.side c = s) {L : List G.Dart} (hL : IsPath c L c) :
    rowSingle G hpos heig c L s ∈ (G.dartGraph hpos heig).graded s L.length := by
  intro v l h
  obtain ⟨rfl, rfl⟩ : v = c ∧ l = L := by
    by_contra h'
    exact h (if_neg h')
  exact ⟨hc, rfl, (isPath_iff.1 hL).1, (isPath_iff.1 hL).2⟩

/-- The value of a composite whose first map is the function of one row. -/
theorem act_rowSingle_apply {c u : V} {s : Bool} (hc : G.side c = s) {a b : List G.Dart}
    (ha : IsPath c a u) (hb : IsPath c b u) (y : V → List G.Dart → ℂ) (v : V)
    {a' r' : List G.Dart} (ha' : a'.length = a.length) :
    (G.dartGraph hpos heig).starCalculus.act a.length b.length
        (rowSingle G hpos heig c (a ++ revWalk Dart.rev b) s) y v (a' ++ r') =
      if v = c ∧ a' = a then
        (G.dartGraph hpos heig).wtProd (revWalk Dart.rev b) * y v (b ++ r') else 0 := by
  set D := G.dartGraph hpos heig
  set K := D.starCalculus
  have hf : rowSingle G hpos heig c (a ++ revWalk Dart.rev b) s ∈
      D.graded s (a.length + b.length) := by
    have := rowSingle_mem hpos heig hc (ha.append (isPath_revWalk hb))
    rwa [List.length_append, length_revWalk] at this
  rw [SliceCalculus.act_apply]
  refine (DartGraph.contract_append (G := D) (b := b.length) _ v (a := a') r' ha').trans ?_
  have key : ∀ e ∈ walks D.src D.tgt (endV D.tgt v a') b.length,
      D.wtProd e * K.ins (s := s) 0 (rowSingle G hpos heig c (a ++ revWalk Dart.rev b) s) y v
        (a' ++ (e ++ (revWalk D.rev e ++ r'))) =
      if e = revWalk Dart.rev b then
        (if v = c ∧ a' = a then D.wtProd (revWalk Dart.rev b) * y v (b ++ r') else 0) else 0 := by
    intro e he
    rw [mem_walks] at he
    have hins := DartGraph.ins_append (G := D) (s := s) hf y v (a := [])
      (b := a' ++ e) (revWalk D.rev e ++ r') rfl (by rw [List.length_append, ha', he.1])
    simp only [List.nil_append, List.append_assoc] at hins
    refine (congrArg (D.wtProd e * ·) hins).trans ?_
    have e₁ : a' ++ e = a ++ revWalk Dart.rev b ↔ a' = a ∧ e = revWalk Dart.rev b :=
      ⟨fun h => List.append_inj h ha', fun h => by rw [h.1, h.2]⟩
    simp only [rowSingle, DartWalk.endV_nil, e₁]
    by_cases he' : e = revWalk Dart.rev b
    · subst he'
      have h₃ : revWalk D.rev (revWalk Dart.rev b) = b := revWalk_revWalk Dart.rev_rev b
      rw [h₃]
      by_cases hv : v = c <;> by_cases h₁ : a' = a <;> simp [hv, h₁]
    · simp [he']
  refine (Finset.sum_congr rfl key).trans ?_
  rw [Finset.sum_ite_eq']
  by_cases h : v = c ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := h
    have hmem : revWalk Dart.rev b ∈ walks D.src D.tgt (endV D.tgt v a') b.length := by
      rw [mem_walks, length_revWalk, show endV D.tgt v a' = u from (isPath_iff.1 ha).2]
      exact ⟨rfl, (isPath_iff.1 (isPath_revWalk hb)).1⟩
    rw [if_pos hmem]
  · rw [if_neg h, ite_self]

/-- The composite of the functions of two rows. -/
theorem act_rowSingle {c u : V} {s : Bool} (hc : G.side c = s) {a b b' r : List G.Dart}
    (ha : IsPath c a u) (hb : IsPath c b u) (hb' : b'.length = b.length)
    (hr : IsPath c (b' ++ r) c) :
    (G.dartGraph hpos heig).starCalculus.act a.length b.length
        (rowSingle G hpos heig c (a ++ revWalk Dart.rev b) s)
        (rowSingle G hpos heig c (b' ++ r) s) =
      if b = b' then (G.dartGraph hpos heig).wtProd (revWalk Dart.rev b) •
        rowSingle G hpos heig c (a ++ r) s else 0 := by
  have hf := rowSingle_mem hpos heig hc (ha.append (isPath_revWalk hb))
  have hy := rowSingle_mem hpos heig hc hr
  rw [List.length_append, length_revWalk] at hf
  rw [List.length_append, hb'] at hy
  refine DartGraph.ext_loops ((G.dartGraph hpos heig).starCalculus.act_mem hf hy) ?_
    fun v l hl => ?_
  · split_ifs with h
    · subst h
      have har : IsPath c (a ++ r) c := by
        rw [isPath_iff] at ha hb hr ⊢
        simp only [isWalk_append, endV_append, ha, hb] at hr ⊢
        exact ⟨⟨trivial, hr.1.2⟩, hr.2⟩
      have := rowSingle_mem hpos heig hc har
      rw [List.length_append] at this
      exact Submodule.smul_mem _ _ this
    · exact Submodule.zero_mem _
  · obtain ⟨a', r', rfl, ha', hr'⟩ := DartGraph.exists_split hl.length_eq
    rw [act_rowSingle_apply hpos heig hc ha hb _ v ha']
    have e₁ : b ++ r' = b' ++ r ↔ b = b' ∧ r' = r :=
      ⟨fun h => List.append_inj h hb'.symm, fun h => by rw [h.1, h.2]⟩
    have e₂ : a' ++ r' = a ++ r ↔ a' = a ∧ r' = r :=
      ⟨fun h => List.append_inj h ha', fun h => by rw [h.1, h.2]⟩
    by_cases h₁ : b = b' <;> by_cases h₂ : v = c <;> by_cases h₃ : a' = a <;>
      simp [rowSingle, e₁, e₂, h₁, h₂, h₃]

/-- The function on loops that is `z` at the loop `L` at the vertex `c` and zero elsewhere. -/
def single (c : V) (L : List G.Dart) (z : ℂ) {k : Colour} : G.Loop k → ℂ :=
  fun l => if l.1 = (c, L) then z else 0

/-- The function of one loop, read on rows. -/
theorem embLoop_single {c : V} {k : Colour} (hc : G.side c = k.1) {L : List G.Dart}
    (hL : IsPath c L c) (hk : L.length = 2 * k.2) (z : ℂ) :
    G.embLoop hpos heig k (single c L z) = z • rowSingle G hpos heig c L k.1 := by
  have h := rowSingle_mem hpos heig hc hL
  rw [hk] at h
  refine DartGraph.ext_loops (embLoop_mem hpos heig k _) (Submodule.smul_mem _ _ h)
    fun v l hl => ?_
  rw [embLoop_apply hpos heig _ ⟨(v, l), (G.isLoop_iff hpos heig).mpr hl⟩]
  simp [single, rowSingle, Prod.ext_iff]

/-- The adjoint of the function of a loop is the function of the loop backwards. -/
theorem star_single (c : V) (L : List G.Dart) (z : ℂ) {k : Colour} :
    (G.planarAlgebra lam hpos).star (single c L z : G.Loop k → ℂ) =
      single c (revWalk Dart.rev L) (conj z) := by
  funext l
  have e : l.reverse.1 = (c, L) ↔ l.1 = (c, revWalk Dart.rev L) := by
    have hr := revWalk_revWalk (rev := Dart.rev (G := G)) Dart.rev_rev
    have h1 : l.reverse.1 = (l.1.1, revWalk Dart.rev l.1.2) := by
      simp [Loop.reverse, revWalk, List.map_reverse]
    rw [h1, Prod.ext_iff, Prod.ext_iff]
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · rw [← show revWalk Dart.rev l.1.2 = L from h]
      exact (hr _).symm
    · show revWalk Dart.rev l.1.2 = L
      rw [show l.1.2 = revWalk Dart.rev L from h]
      exact hr _
  show conj (single c L z l.reverse) = _
  simp only [single, e]
  split_ifs <;> simp

/-- The functions of two loops joined along some of their points. -/
theorem join_single {c u : V} {s : Bool} (hc : G.side c = s) {a b b' r : List G.Dart}
    (ha : IsPath c a u) (hb : IsPath c b u) (hb' : b'.length = b.length)
    (hr : IsPath c (b' ++ r) c) {k l m j : ℕ} (hj : j = b.length)
    (hk' : a.length + b.length = 2 * k) (hl' : b.length + r.length = 2 * l) (hk : j ≤ 2 * k)
    (hl : j ≤ 2 * l) (hm : k + l = m + j)
    (z z' : ℂ) :
    join (G.planarAlgebra lam hpos) j (single c (a ++ revWalk Dart.rev b) z : G.Loop (s, k) → ℂ)
        (single c (b' ++ r) z' : G.Loop (s, l) → ℂ) hk hl hm =
      if b = b' then
        single c (a ++ r) (z * z' * (G.dartGraph hpos heig).wtProd (revWalk Dart.rev b))
      else 0 := by
  subst hj
  refine embLoop_injective hpos heig _ ?_
  have hab : IsPath c (a ++ revWalk Dart.rev b) c := ha.append (isPath_revWalk hb)
  rw [embLoop_join hpos heig, embLoop_single hpos heig hc hab (by simpa using hk'),
    embLoop_single hpos heig hc hr (by simpa [hb'] using hl'), map_smul, map_smul,
    LinearMap.smul_apply, show 2 * k - b.length = a.length by omega,
    act_rowSingle hpos heig hc ha hb hb' hr]
  split_ifs with h
  · subst h
    have har : IsPath c (a ++ r) c := by
      rw [isPath_iff] at ha hb hr ⊢
      simp only [isWalk_append, endV_append, ha, hb] at hr ⊢
      exact ⟨⟨trivial, hr.1.2⟩, hr.2⟩
    rw [embLoop_single hpos heig hc har (by simp; omega), smul_smul, smul_smul]
    congr 1
    ring
  · simp


/-- The product of loop functions is the action of the first one on the second one. -/
theorem embLoop_mul {s : Bool} {n : ℕ} (x y : G.Loop (s, n) → ℂ) :
    G.embLoop hpos heig (s, n) ((G.planarAlgebra lam hpos).mul x y) =
      (G.dartGraph hpos heig).starCalculus.act n n (G.embLoop hpos heig (s, n) x)
        (G.embLoop hpos heig (s, n) y) := by
  set K := (G.dartGraph hpos heig).starCalculus
  rw [Operations.mul, embLoop_act hpos heig, SliceCalculus.act_apply,
    K.ins_zero_comm (embLoop_mem hpos heig (s, n) x) (embLoop_mem hpos heig (s, n) y)
      ⟨n, two_mul n⟩]
  show K.eval _ (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) _ = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  show K.contract _ _ (K.ins (2 * n) (G.embLoop hpos heig (s, n) y)
    (K.ins 0 (G.embLoop hpos heig (s, n) x) (K.unit s))) = _
  rw [K.ins_unit (embLoop_mem hpos heig (s, n) x)]

/-- A further strand is a cup in the middle. -/
theorem embLoop_incl {s : Bool} {n : ℕ} (x : G.Loop (s, n) → ℂ) :
    G.embLoop hpos heig (s, n + 1) ((G.planarAlgebra lam hpos).incl x) =
      (G.dartGraph hpos heig).starCalculus.cup n (G.embLoop hpos heig (s, n) x) := by
  set K := (G.dartGraph hpos heig).starCalculus
  rw [Operations.incl, embLoop_act hpos heig]
  show K.cup n (K.ins 0 (G.embLoop hpos heig (s, n) x) (K.unit s)) = _
  rw [K.ins_unit (embLoop_mem hpos heig (s, n) x)]

section Trace

variable {c : V} (hc : G.side c = false) (huniq : ∀ v, G.side v = false → v = c)

include hc huniq

omit [DecidableEq V] [DecidableEq G.Dart] in
/-- With one vertex on the side `+` the scalar of a loop function without points is its value at the
loop of length zero. -/
theorem scalar_eq_apply (x : G.Loop (false, 0) → ℂ) :
    (G.planarAlgebra lam hpos).scalar false x = x ⟨(c, []), hc, rfl, rfl⟩ := by
  have hloop : ∀ l : G.Loop (false, 0), l = ⟨(c, []), hc, rfl, rfl⟩ := fun l =>
    Subtype.ext (Prod.ext (huniq _ l.2.1) (List.eq_nil_of_length_eq_zero l.2.2.1))
  have hempty : ∀ l, (G.planarAlgebra lam hpos).empty false l = 1 := fun l => by
    rw [hloop l]
    rfl
  have hsmul : x ⟨(c, []), hc, rfl, rfl⟩ • (G.planarAlgebra lam hpos).empty false = x :=
    funext fun l => by rw [Pi.smul_apply, hempty, smul_eq_mul, mul_one, hloop l]
  have hu : ∃! z : ℂ, z • (G.planarAlgebra lam hpos).empty false = x := ⟨_, hsmul, fun z hz => by
    have e := congrFun hz ⟨(c, []), hc, rfl, rfl⟩
    rw [← e]
    exact ((congrArg (z * ·) (hempty _)).trans (mul_one z)).symm⟩
  rw [Operations.scalar, dif_pos hu]
  exact hu.unique hu.exists.choose_spec hsmul

/-- The trace of the function of a path and back. -/
theorem rightTrace_single {u : V} {a : List G.Dart} (ha : IsPath c a u) {n : ℕ} (hn : a.length = n)
    (z : ℂ) :
    (G.planarAlgebra lam hpos).rightTrace
        (single c (a ++ revWalk Dart.rev a) z : G.Loop (false, n) → ℂ) =
      z * (G.dartGraph hpos heig).wtProd a := by
  set D := G.dartGraph hpos heig
  set K := D.starCalculus
  have haa : IsPath c (a ++ revWalk Dart.rev a) c := ha.append (isPath_revWalk ha)
  rw [Operations.rightTrace, scalar_eq_apply hpos hc huniq]
  refine (embLoop_apply hpos heig _ ⟨(c, []), hc, rfl, rfl⟩).symm.trans ?_
  rw [embLoop_act hpos heig]
  show K.eval _ (Slice.disc 0 () :: maxes 0 n) (K.unit false) c [] = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  show K.contract 0 n (K.ins 0 (G.embLoop hpos heig (false, n) _) (K.unit false)) c [] = _
  rw [K.ins_unit (embLoop_mem hpos heig (false, n) _),
    embLoop_single hpos heig hc haa (by simp [hn, two_mul])]
  refine (DartGraph.contract_append (G := D) (b := n) _ c (a := []) [] rfl).trans ?_
  rw [Finset.sum_eq_single a]
  · simp [rowSingle, mul_comm, D, dartGraph]
  · intro e he hea
    have he' := mem_walks.1 he
    have : ¬ (e ++ revWalk Dart.rev e = a ++ revWalk Dart.rev a) := fun h =>
      hea (List.append_inj h (he'.1.trans hn.symm)).1
    simp [rowSingle, this, D, dartGraph]
  · intro h
    exact absurd (mem_walks.2 ⟨hn, (isPath_iff.1 ha).1⟩) h

end Trace


omit [DecidableEq G.Dart] in
/-- The weights along a path telescope. -/
theorem wtProd_path {v w : V} {l : List G.Dart} (h : IsPath v l w) :
    (G.dartGraph hpos heig).wtProd l = (√(lam w / lam v) : ℂ) := by
  induction l generalizing v with
  | nil =>
    obtain rfl : v = w := h
    simp [(hpos v).ne']
  | cons d l ih =>
    obtain ⟨rfl, h⟩ := h
    rw [DartGraph.wtProd_cons, ih h]
    show (√(lam d.dst / lam d.src) : ℂ) * _ = _
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (hpos _).le (hpos _).le), mul_comm,
      div_mul_div_cancel₀ (hpos _).ne']

omit [DecidableEq G.Dart] in
/-- A path and the path backwards have inverse weights. -/
theorem wtProd_mul_wtProd_revWalk {v w : V} {l : List G.Dart} (h : IsPath v l w) :
    (G.dartGraph hpos heig).wtProd l * (G.dartGraph hpos heig).wtProd (revWalk Dart.rev l) = 1 := by
  rw [wtProd_path hpos heig h, wtProd_path hpos heig (isPath_revWalk h), ← Complex.ofReal_mul,
    ← Real.sqrt_mul (div_nonneg (hpos _).le (hpos _).le), div_mul_div_cancel₀ (hpos _).ne',
    div_self (hpos _).ne', Real.sqrt_one, Complex.ofReal_one]

/-- The product of the functions of two loops. -/
theorem mul_single {c u : V} {s : Bool} (hc : G.side c = s) {a b b' r : List G.Dart}
    (ha : IsPath c a u) (hb : IsPath c b u) (hb' : b'.length = b.length)
    (hr : IsPath c (b' ++ r) c) {n : ℕ} (han : a.length = n) (hbn : b.length = n)
    (hrn : r.length = n) (z z' : ℂ) :
    (G.planarAlgebra lam hpos).mul (single c (a ++ revWalk Dart.rev b) z : G.Loop (s, n) → ℂ)
        (single c (b' ++ r) z' : G.Loop (s, n) → ℂ) =
      if b = b' then
        single c (a ++ r) (z * z' * (G.dartGraph hpos heig).wtProd (revWalk Dart.rev b))
      else 0 := by
  refine embLoop_injective hpos heig _ ?_
  have hab : IsPath c (a ++ revWalk Dart.rev b) c := ha.append (isPath_revWalk hb)
  have key := act_rowSingle hpos heig hc ha hb hb' hr
  rw [han, hbn] at key
  rw [embLoop_mul hpos heig, embLoop_single hpos heig hc hab (by simp [han, hbn, two_mul]),
    embLoop_single hpos heig hc hr (by simp [hb', hbn, hrn, two_mul]), map_smul, map_smul,
    LinearMap.smul_apply, key]
  split_ifs with h
  · subst h
    have har : IsPath c (a ++ r) c := by
      rw [isPath_iff] at ha hb hr ⊢
      simp only [isWalk_append, endV_append, ha, hb] at hr ⊢
      exact ⟨⟨trivial, hr.1.2⟩, hr.2⟩
    rw [embLoop_single hpos heig hc har (by simp [han, hrn, two_mul]), smul_smul, smul_smul]
    congr 1
    ring
  · simp

/-- The normalised function of a path and back is a minimal projection. -/
theorem isMinimalProjection_single {c u : V} {s : Bool} (hc : G.side c = s) {a : List G.Dart}
    (ha : IsPath c a u) {n : ℕ} (hn : a.length = n) :
    (G.planarAlgebra lam hpos).IsMinimalProjection
      (single c (a ++ revWalk Dart.rev a) ((G.dartGraph hpos heig).wtProd a) :
        G.Loop (s, n) → ℂ) := by
  subst hn
  set D := G.dartGraph hpos heig
  have hrr := revWalk_revWalk (rev := Dart.rev (G := G)) Dart.rev_rev
  have haa : IsPath c (a ++ revWalk Dart.rev a) c := ha.append (isPath_revWalk ha)
  have hreal : conj (D.wtProd a) = D.wtProd a := by
    rw [wtProd_path hpos heig ha, Complex.conj_ofReal]
  have hone := wtProd_mul_wtProd_revWalk hpos heig ha
  have hne : D.wtProd a ≠ 0 := left_ne_zero_of_mul_eq_one hone
  have hloop : G.IsLoop (s, a.length) (c, a ++ revWalk Dart.rev a) :=
    ⟨hc, by simp [two_mul], haa⟩
  have hsmul : ∀ z : ℂ, (single c (a ++ revWalk Dart.rev a) z : G.Loop (s, a.length) → ℂ)
      ⟨_, hloop⟩ = z := fun z => if_pos rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [star_single, hreal, revWalk_append, hrr]
  · rw [mul_single hpos heig hc ha ha rfl haa rfl rfl (by simp), if_pos rfl, mul_assoc, hone,
      mul_one]
  · intro h
    have := congrFun h ⟨_, hloop⟩
    rw [hsmul] at this
    exact hne this
  · intro q hq hpq
    have e₁ : ∀ v (a' r' : List G.Dart), a'.length = a.length →
        G.embLoop hpos heig (s, a.length) q v (a' ++ r') =
          if v = c ∧ a' = a then G.embLoop hpos heig (s, a.length) q v (a ++ r') else 0 := by
      intro v a' r' ha'
      conv_lhs => rw [← hpq]
      rw [embLoop_mul hpos heig, embLoop_single hpos heig hc haa (by simp [two_mul]), map_smul,
        LinearMap.smul_apply]
      show D.wtProd a * _ = _
      rw [act_rowSingle_apply hpos heig hc ha ha _ _ ha']
      split_ifs with h
      · rw [← mul_assoc, hone, one_mul]
      · exact mul_zero _
    have e₂ : ∀ v (l : List G.Dart), G.embLoop hpos heig (s, a.length) q v l =
        conj (G.embLoop hpos heig (s, a.length) q v (revWalk Dart.rev l)) := by
      intro v l
      conv_lhs => rw [← hq.1, embLoop_star hpos heig]
      rfl
    have hq' : q = single c (a ++ revWalk Dart.rev a) (q ⟨_, hloop⟩) := by
      funext ⟨⟨v, l⟩, hl⟩
      obtain ⟨a', r', rfl, ha', hr'⟩ := DartGraph.exists_split
        (show l.length = a.length + a.length by rw [← two_mul]; exact hl.2.1)
      refine (embLoop_apply hpos heig q ⟨(v, a' ++ r'), hl⟩).symm.trans ?_
      show G.embLoop hpos heig (s, a.length) q v (a' ++ r') =
        if (v, a' ++ r') = (c, a ++ revWalk Dart.rev a) then q ⟨_, hloop⟩ else 0
      by_cases h : v = c ∧ a' = a
      · obtain ⟨rfl, rfl⟩ := h
        by_cases h' : r' = revWalk Dart.rev a'
        · subst h'
          rw [if_pos rfl]
          exact embLoop_apply hpos heig q ⟨_, hloop⟩
        · rw [if_neg (by simpa using h'), e₂, revWalk_append, e₁ _ _ _ (by simpa using hr'),
            if_neg, map_zero]
          rintro ⟨-, h⟩
          exact h' (by rw [← h, hrr])
      · rw [e₁ _ _ _ ha', if_neg h, if_neg]
        intro h'
        rw [Prod.mk.injEq] at h'
        exact h ⟨h'.1, (List.append_inj h'.2 ha').1⟩
    rcases eq_or_ne (q ⟨_, hloop⟩) 0 with h0 | h0
    · left
      rw [hq', h0]
      funext l
      exact ite_self _
    · right
      have h2 := hq.2
      rw [hq', mul_single hpos heig hc ha ha rfl haa rfl rfl (by simp), if_pos rfl] at h2
      have h3 := congrFun h2 ⟨_, hloop⟩
      rw [hsmul, hsmul, mul_assoc] at h3
      have h4 : q ⟨_, hloop⟩ * D.wtProd (revWalk Dart.rev a) = 1 :=
        mul_left_cancel₀ h0 (h3.trans (mul_one _).symm)
      rw [hq']
      congr 1
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hone) (h4.trans hone.symm)


section Basis

variable {c : V} (hc : G.side c = false) (huniq : ∀ v, G.side v = false → v = c)
  {ξ : V → List G.Dart} (hξ : ∀ v, IsPath c (ξ v) v)

omit [Fintype V] [DecidableEq V] [DecidableEq G.Dart] in
include hc in
/-- The parity of the length of a path is given by the side of its end. -/
theorem bodd_length {v : V} {l : List G.Dart} (h : IsPath c l v) : l.length.bodd = G.side v := by
  have key : ∀ {u : V} {l : List G.Dart}, IsPath u l v →
      l.length.bodd = (G.side u ^^ G.side v) := by
    intro u l h
    induction l generalizing u with
    | nil =>
      obtain rfl : u = v := h
      simp
    | cons d l ih =>
      obtain ⟨rfl, h⟩ := h
      have hd := G.side_ne d.src d.dst fun h0 => (h0 ▸ d.index).elim0
      rw [List.length_cons, Nat.bodd_succ, ih h]
      revert hd
      cases G.side d.src <;> cases G.side d.dst <;> cases G.side v <;> simp
  rw [key h, hc, Bool.false_xor]

omit [Fintype V] [DecidableEq V] [DecidableEq G.Dart] in
/-- A path there and another one back, backwards. -/
theorem revWalk_append_revWalk (a b : List G.Dart) :
    revWalk Dart.rev (a ++ revWalk Dart.rev b) = b ++ revWalk Dart.rev a := by
  rw [revWalk_append, revWalk_revWalk Dart.rev_rev]

omit [DecidableEq G.Dart] in
/-- The weight of a path is real. -/
theorem conj_wtProd {v w : V} {l : List G.Dart} (h : IsPath v l w) :
    conj ((G.dartGraph hpos heig).wtProd l) = (G.dartGraph hpos heig).wtProd l := by
  rw [wtProd_path hpos heig h, Complex.conj_ofReal]

omit [DecidableEq G.Dart] in
/-- Paths with the same ends have the same weight. -/
theorem wtProd_eq {v w : V} {l l' : List G.Dart} (h : IsPath v l w) (h' : IsPath v l' w) :
    (G.dartGraph hpos heig).wtProd l = (G.dartGraph hpos heig).wtProd l' := by
  rw [wtProd_path hpos heig h, wtProd_path hpos heig h']

omit [DecidableEq G.Dart] in
/-- The weights of a path and of another one with the same ends backwards cancel. -/
theorem mul_mul_wtProd_revWalk {v w : V} {l l' : List G.Dart} (h : IsPath v l w)
    (h' : IsPath v l' w) (z : ℂ) :
    z * (G.dartGraph hpos heig).wtProd l *
      (G.dartGraph hpos heig).wtProd (revWalk Dart.rev l') = z := by
  rw [wtProd_eq hpos heig h h', mul_assoc, wtProd_mul_wtProd_revWalk hpos heig h', mul_one]

include hc hξ in
/-- The functions of the paths to the neighbours of `v` and back add up to the function of the path
to `v` and back, with a further strand. -/
theorem sum_single (v : V) :
    ∑ w, ∑ i : Fin (G.adj v w),
      (single c (ξ v ++ [⟨v, w, i⟩] ++ revWalk Dart.rev (ξ v ++ [⟨v, w, i⟩]))
        ((G.dartGraph hpos heig).wtProd (ξ w)) : G.Loop (false, (ξ v).length + 1) → ℂ) =
      (G.planarAlgebra lam hpos).incl (single c (ξ v ++ revWalk Dart.rev (ξ v))
        ((G.dartGraph hpos heig).wtProd (ξ v))) := by
  set D := G.dartGraph hpos heig
  set K := D.starCalculus
  have hvv : IsPath c (ξ v ++ revWalk Dart.rev (ξ v)) c := (hξ v).append (isPath_revWalk (hξ v))
  refine funext fun γ => ?_
  obtain ⟨a, b, hab, ha, hb⟩ := DartGraph.exists_split
    (show γ.1.2.length = (ξ v).length + ((ξ v).length + 2) by
      have := γ.2.2.1
      simp only at this
      omega)
  obtain ⟨d, d', r, rfl⟩ : ∃ d d' r, b = d :: d' :: r := by
    match b with
    | [] => simp at hb
    | [_] => simp at hb
    | d :: d' :: r => exact ⟨d, d', r, rfl⟩
  have hr : r.length = (ξ v).length := by simpa using hb
  have e : (G.planarAlgebra lam hpos).incl
        (single c (ξ v ++ revWalk Dart.rev (ξ v)) (D.wtProd (ξ v))) γ =
      if d' = d.rev ∧ d.src = endV Dart.dst γ.1.1 a then D.wt d * (D.wtProd (ξ v) *
        if γ.1.1 = c ∧ a ++ r = ξ v ++ revWalk Dart.rev (ξ v) then 1 else 0) else 0 := by
    refine (embLoop_apply hpos heig _ γ).symm.trans ?_
    rw [embLoop_incl hpos heig, embLoop_single hpos heig hc hvv (by simp [two_mul]), hab]
    exact DartGraph.cup_append (G := D) (s := false) _ γ.1.1 d d' r ha
  rw [e, Finset.sum_apply]
  simp only [Finset.sum_apply, single]
  have e' : ∀ w (i : Fin (G.adj v w)),
      (γ.1 = (c, ξ v ++ [⟨v, w, i⟩] ++ revWalk Dart.rev (ξ v ++ [⟨v, w, i⟩]))) ↔
      γ.1.1 = c ∧ a = ξ v ∧ d = ⟨v, w, i⟩ ∧ d' = d.rev ∧ r = revWalk Dart.rev (ξ v) := by
    intro w i
    rw [Prod.ext_iff, hab]
    refine and_congr Iff.rfl ?_
    constructor
    · intro h
      simp only [revWalk_append, List.append_assoc] at h
      obtain ⟨h1, h2⟩ := List.append_inj h ha
      simp only [revWalk_cons, revWalk_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact ⟨h1, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp [revWalk_append]
  simp only [e']
  by_cases h : γ.1.1 = c ∧ a = ξ v ∧ d.src = v ∧ d' = d.rev ∧ r = revWalk Dart.rev (ξ v)
  · obtain ⟨h1, rfl, h2, rfl, rfl⟩ := h
    subst h2
    have hend : endV Dart.dst c (ξ d.src) = d.src := (isPath_iff.1 (hξ d.src)).2
    rw [Finset.sum_eq_single d.dst, Finset.sum_eq_single d.index, if_pos ⟨h1, rfl, rfl, rfl, rfl⟩,
      if_pos ⟨rfl, by rw [h1, hend]⟩, if_pos ⟨h1, rfl⟩, mul_one,
      wtProd_eq hpos heig (hξ d.dst) (l' := ξ d.src ++ [d]) ((hξ d.src).append ⟨rfl, rfl⟩),
      DartGraph.wtProd_append, mul_comm]
    · simp [D]
    · rintro i - hi
      refine if_neg fun h' => hi ?_
      have := h'.2.2.1
      cases d
      cases this
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
    · rintro w - hw
      refine Finset.sum_eq_zero fun i _ => if_neg fun h' => hw ?_
      rw [h'.2.2.1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun i _ => if_neg fun h' => h
      ⟨h'.1, h'.2.1, by rw [h'.2.2.1], h'.2.2.2⟩]
    split_ifs with h1 h2
    · obtain ⟨h3, h4⟩ := List.append_inj h2.2 ha
      refine absurd ⟨h2.1, h3, ?_, h1.1, h4⟩ h
      rw [h1.2, h2.1, h3]
      exact (isPath_iff.1 (hξ v)).2
    · simp
    · rfl

/-- The edge basis of a choice of paths from the only vertex on the side `+`. -/
def pathBasis : EdgeBasis (G.planarAlgebra lam hpos) G where
  depth v := (ξ v).length
  bodd_depth v := bodd_length hc (hξ v)
  proj v := single c (ξ v ++ revWalk Dart.rev (ξ v)) ((G.dartGraph hpos heig).wtProd (ξ v))
  isMinimalProjection v := isMinimalProjection_single hpos heig hc (hξ v) rfl
  box v w i := single c (ξ w ++ revWalk Dart.rev (ξ v ++ [⟨v, w, i⟩]))
    ((G.dartGraph hpos heig).wtProd (ξ w))
  mulStar_box v w i j := by
    have hvi : ∀ i, IsPath c (ξ v ++ [⟨v, w, i⟩]) w := fun i => (hξ v).append ⟨rfl, rfl⟩
    have hm := two_mul_mid (fun v => bodd_length hc (hξ v)) i
    rw [mulStar, star_single, conj_wtProd hpos heig (hξ w), revWalk_append_revWalk,
      join_single hpos heig hc (hξ w) (hvi i) (by simp) ((hvi j).append (isPath_revWalk (hξ w)))
        (by simp) (by simp; omega) (by simp; omega),
      mul_mul_wtProd_revWalk hpos heig (hξ w) (hvi i)]
    have e : (ξ v ++ [(⟨v, w, i⟩ : G.Dart)] = ξ v ++ [⟨v, w, j⟩]) ↔ i = j := by
      simp
    simp only [e]
  sum_starMul_box v := by
    refine Eq.trans (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_)
      (sum_single hpos heig hc hξ v)
    have hvi : IsPath c (ξ v ++ [⟨v, w, i⟩]) w := (hξ v).append ⟨rfl, rfl⟩
    have hm := two_mul_mid (fun v => bodd_length hc (hξ v)) i
    rw [starMul, star_single, conj_wtProd hpos heig (hξ w), revWalk_append_revWalk,
      join_single hpos heig hc hvi (hξ w) rfl ((hξ w).append (isPath_revWalk hvi))
        rfl (by simp; omega) (by simp; omega), if_pos rfl,
      mul_mul_wtProd_revWalk hpos heig (hξ w) (hξ w)]
  box_reverse v w i := by
    have hvi : IsPath c (ξ v ++ [⟨v, w, i⟩]) w := (hξ v).append ⟨rfl, rfl⟩
    have hm := two_mul_mid (fun v => bodd_length hc (hξ v)) i
    rw [bend, star_single, conj_wtProd hpos heig (hξ w), revWalk_append_revWalk,
      List.append_assoc, join_single hpos heig hc (hξ v) (hξ v) rfl (by
        rw [← List.append_assoc]
        exact hvi.append (isPath_revWalk (hξ w)))
        rfl (by omega) (by simp; omega), if_pos rfl]
    have htr : ∀ u, ((G.planarAlgebra lam hpos).rightTrace (single c (ξ u ++ revWalk Dart.rev (ξ u))
        ((G.dartGraph hpos heig).wtProd (ξ u)) : G.Loop (false, (ξ u).length) → ℂ)).re =
        lam u / lam c := by
      intro u
      rw [rightTrace_single hpos heig hc huniq (hξ u) rfl, DartGraph.wtProd_mul_wtProd _
        (isPath_iff.1 (hξ u)).1]
      show ((lam (endV Dart.dst c (ξ u)) : ℂ) / (lam c : ℂ)).re = _
      rw [(isPath_iff.1 (hξ u)).2, ← Complex.ofReal_div, Complex.ofReal_re]
    have hL : ξ v ++ revWalk Dart.rev (ξ w ++ [(⟨w, v, i.cast (G.adj_comm v w)⟩ : G.Dart)]) =
        ξ v ++ ([⟨v, w, i⟩] ++ revWalk Dart.rev (ξ w)) := by
      rw [revWalk_append]
      rfl
    have hz : (G.dartGraph hpos heig).wtProd (ξ v) =
        (√(lam v / lam c / (lam w / lam c)) : ℂ) * ((G.dartGraph hpos heig).wtProd (ξ v) *
          (G.dartGraph hpos heig).wtProd (ξ w) *
            (G.dartGraph hpos heig).wtProd (revWalk Dart.rev (ξ v))) := by
      rw [mul_right_comm, wtProd_mul_wtProd_revWalk hpos heig (hξ v), one_mul,
        wtProd_path hpos heig (hξ v), wtProd_path hpos heig (hξ w), ← Complex.ofReal_mul,
        ← Real.sqrt_mul (by have := hpos v; have := hpos w; have := hpos c; positivity),
        div_mul_cancel₀ _ (div_pos (hpos w) (hpos c)).ne']
    rw [htr, htr, hL]
    funext γ
    show (if _ then _ else _) = _ * (if _ then _ else _)
    split_ifs
    · exact hz
    · exact (mul_zero _).symm


/-- The weights of the edge basis of a choice of paths are those of the graph, divided by the weight
of the vertex at which the paths start. -/
theorem pathBasis_weight (v : V) :
    (pathBasis hpos heig hc huniq hξ).weight v = lam v / lam c := by
  show ((G.planarAlgebra lam hpos).rightTrace (single c (ξ v ++ revWalk Dart.rev (ξ v))
        ((G.dartGraph hpos heig).wtProd (ξ v)) : G.Loop (false, (ξ v).length) → ℂ)).re = _
  rw [rightTrace_single hpos heig hc huniq (hξ v) rfl, DartGraph.wtProd_mul_wtProd _
        (isPath_iff.1 (hξ v)).1]
  show ((lam (endV Dart.dst c (ξ v)) : ℂ) / (lam c : ℂ)).re = _
  rw [(isPath_iff.1 (hξ v)).2, ← Complex.ofReal_div, Complex.ofReal_re]

end Basis

end LoopFunction

end Published.PlanarAlgebra
