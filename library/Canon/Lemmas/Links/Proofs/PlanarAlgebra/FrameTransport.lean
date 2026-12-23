import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.BipartiteGraph
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices
import Canon.Lemmas.PlanarAlgebra.Embedding.ModelHom

/-!
# Edge frames of a calculus as edge frames of a planar algebra

A calculus of cups, caps and insertions has a planar algebra, and this has a calculus again. The two
calculi agree on boxes with an even number of marked points. So an edge frame of the first calculus,
with any set of darts, becomes an edge frame of the second one, with the darts of a multigraph, and
both give the same coefficients at loops.

## Main definitions

* `Published.Links.FrameTransport.IsEvenIso`: two calculi agree in even degrees.
* `Published.Links.FrameTransport.transport`: a frame of one calculus as a frame of the other one.
* `Published.Links.FrameTransport.boxFrame`: the frame of the planar algebra of a calculus.

## Main results

* `Published.Links.FrameTransport.isEvenIso`: a calculus and the calculus of its planar algebra.
* `Published.Links.FrameTransport.phi_boxFrame`: the coefficients at loops agree.
-/

noncomputable section

open PlanarEmbedding DartWalk

namespace Published.Links.FrameTransport

section EvenIso

variable {W W' : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  [∀ s, AddCommGroup (W' s)] [∀ s, Module ℂ (W' s)]

/-- The maps `f` identify the boxes with an even number of marked points of two calculi: they are
bijections and respect minima, maxima, insertions, reflection and the coefficient of the empty
diagram. -/
structure IsEvenIso (K : SubfactorCalculus W) (K' : SubfactorCalculus W')
    (f : ∀ s, ℕ → W s →ₗ[ℂ] W' s) : Prop where
  mem : ∀ {s m y}, Even m → y ∈ K.gr s m → f s m y ∈ K'.gr s m
  eq_zero : ∀ {s m y}, Even m → y ∈ K.gr s m → f s m y = 0 → y = 0
  exists_eq : ∀ {s m z}, Even m → z ∈ K'.gr s m → ∃ y ∈ K.gr s m, f s m y = z
  cup : ∀ {s m p y}, Even m → y ∈ K.gr s m → p ≤ m →
    f s (m + 2) (K.cup p y) = K'.cup p (f s m y)
  cap : ∀ {s m p y}, Even m → y ∈ K.gr s (m + 2) → p ≤ m →
    f s m (K.cap p y) = K'.cap p (f s (m + 2) y)
  ins : ∀ {s t m j p x y}, Even m → Even j → t = shade s p → x ∈ K.gr t j → y ∈ K.gr s m →
    p ≤ m → f s (m + j) (K.ins p x y) = K'.ins p (f t j x) (f s m y)
  adj : ∀ {s m y}, Even m → y ∈ K.gr s m → f s m (K.adj y) = K'.adj (f s m y)
  coeff : ∀ {s y}, y ∈ K.gr s 0 → K'.coeff (f s 0 y) = K.coeff y

namespace IsEvenIso

variable {K : SubfactorCalculus W} {K' : SubfactorCalculus W'} {f : ∀ s, ℕ → W s →ₗ[ℂ] W' s}
  (hf : IsEvenIso K K' f) {s : Bool}
include hf

/-- Two boxes with the same image are equal. -/
theorem injOn {m : ℕ} {y z : W s} (hm : Even m) (hy : y ∈ K.gr s m) (hz : z ∈ K.gr s m)
    (h : f s m y = f s m z) : y = z :=
  sub_eq_zero.1 (hf.eq_zero hm (Submodule.sub_mem _ hy hz) (by rw [map_sub, h, sub_self]))

/-- Nested maxima agree. -/
theorem contract {b c m : ℕ} {y : W s} (hm : Even m) (hy : y ∈ K.gr s (m + (b + b)))
    (hc : c ≤ m) : f s m (K.contract c b y) = K'.contract c b (f s (m + (b + b)) y) := by
  induction b generalizing c m with
  | zero => rfl
  | succ b ih =>
    have hy' : y ∈ K.gr s (m + 2 + (b + b)) := by convert hy using 2; omega
    rw [SliceCalculus.contract_succ, SliceCalculus.contract_succ,
      hf.cap hm (K.contract_mem hy' (by omega)) hc, ih (hm.add even_two) hy' (by omega)]
    congr 4
    omega

/-- The actions agree. -/
theorem act {b c m n k : ℕ} {x y : W s} (hx : x ∈ K.gr s m) (hy : y ∈ K.gr s n) (hm : Even m)
    (hn : Even n) (hcb : m = c + b) (hb : b ≤ n) (hk : k + b = c + n) :
    f s k (K.act c b x y) = K'.act c b (f s m x) (f s n y) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain rfl : k = c + r := by omega
  subst hcb
  have h := K.ins_mem (shade_zero s).symm hx hy (Nat.zero_le _)
  have e : b + r + (c + b) = c + r + (b + b) := by omega
  have hcr : Even (c + r) := by
    rw [Nat.even_iff] at hm hn ⊢
    omega
  rw [SliceCalculus.act_apply, SliceCalculus.act_apply, hf.contract hcr (e ▸ h) (by omega), ← e,
    hf.ins hn hm (shade_zero s).symm hx hy (Nat.zero_le _)]

omit hf in
/-- The number of marked points of the action of a box. -/
theorem act_mem {b c m n k : ℕ} {x y : W s} (hx : x ∈ K.gr s m) (hy : y ∈ K.gr s n)
    (hcb : m = c + b) (hb : b ≤ n) (hk : k + b = c + n) : K.act c b x y ∈ K.gr s k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain rfl : k = c + r := by omega
  subst hcb
  exact K.act_mem hx hy

end IsEvenIso

/-! ### Frames -/

variable {K : SubfactorCalculus W} {K' : SubfactorCalculus W'} {f : ∀ s, ℕ → W s →ₗ[ℂ] W' s}
  (hf : IsEvenIso K K' f) {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (F : EdgeFrame K' V E)

/-- The box of the projection at a vertex. -/
def projBox (v : V) : W false := (hf.exists_eq (Even.add_self _) (F.proj_mem v)).choose

/-- It has the marked points of the projection. -/
theorem projBox_mem (v : V) : projBox hf F v ∈ K.gr false (F.dep v + F.dep v) :=
  (hf.exists_eq (Even.add_self _) (F.proj_mem v)).choose_spec.1

/-- Its image is the projection. -/
theorem map_projBox (v : V) : f false (F.dep v + F.dep v) (projBox hf F v) = F.proj v :=
  (hf.exists_eq (Even.add_self _) (F.proj_mem v)).choose_spec.2

/-- The box of a dart. -/
def edgeBox (e : E) : W false := (hf.exists_eq (F.dep_parity e) (F.edge_mem e)).choose

/-- It has the marked points of the box of the other frame. -/
theorem edgeBox_mem (e : E) :
    edgeBox hf F e ∈ K.gr false (F.dep (F.src e) + 1 + F.dep (F.tgt e)) :=
  (hf.exists_eq (F.dep_parity e) (F.edge_mem e)).choose_spec.1

/-- Its image is the box of the other frame. -/
theorem map_edgeBox (e : E) :
    f false (F.dep (F.src e) + 1 + F.dep (F.tgt e)) (edgeBox hf F e) = F.edge e :=
  (hf.exists_eq (F.dep_parity e) (F.edge_mem e)).choose_spec.2

/-- A frame of one calculus is a frame of the other. -/
def transport : EdgeFrame K V E where
  src := F.src
  tgt := F.tgt
  rev := F.rev
  rev_rev := F.rev_rev
  src_rev := F.src_rev
  dep := F.dep
  lam := F.lam
  lam_pos := F.lam_pos
  proj := projBox hf F
  edge := edgeBox hf F
  dep_parity := F.dep_parity
  proj_mem := projBox_mem hf F
  adj_proj v := by
    have hm := projBox_mem hf F v
    refine hf.injOn (Even.add_self _) (K.adj_mem hm) hm ?_
    rw [hf.adj (Even.add_self _) hm, map_projBox, F.adj_proj]
  proj_act v := by
    have hm := projBox_mem hf F v
    refine hf.injOn (Even.add_self _) (K.act_mem hm hm) hm ?_
    rw [hf.act hm hm (Even.add_self _) (Even.add_self _) rfl (by omega) (by omega), map_projBox,
      F.proj_act]
  trace_proj v := by
    have hm := projBox_mem hf F v
    have hm' : projBox hf F v ∈ K.gr false (0 + (F.dep v + F.dep v)) := by rwa [Nat.zero_add]
    rw [← F.trace_proj v, ← hf.coeff (K.contract_mem hm' le_rfl), hf.contract Even.zero hm' le_rfl,
      Nat.zero_add, map_projBox]
  schur v w x hvw hx hv hw hne := by
    have hmv := projBox_mem hf F v
    have hmw := projBox_mem hf F w
    refine hf.eq_zero hvw hx (F.schur v w _ hvw (hf.mem hvw hx) ?_ ?_ hne)
    · rw [← map_projBox hf F v, ← hf.act (k := F.dep v + F.dep w) hmv hx (Even.add_self _) hvw rfl
        (by omega) (by omega), hv]
    · rw [← map_projBox hf F w, ← hf.act (k := F.dep v + F.dep w) hx hmw hvw (Even.add_self _) rfl
        (by omega) (by omega), hw]
  scalar v x hx hl hr := by
    have hm := projBox_mem hf F v
    have hx' : x ∈ K.gr false (0 + (F.dep v + F.dep v)) := by rwa [Nat.zero_add]
    have h := F.scalar v _ (hf.mem (Even.add_self _) hx)
      (by rw [← map_projBox hf F v, ← hf.act (k := F.dep v + F.dep v) hm hx (Even.add_self _)
        (Even.add_self _) rfl (by omega) (by omega), hl])
      (by rw [← map_projBox hf F v, ← hf.act (k := F.dep v + F.dep v) hx hm (Even.add_self _)
        (Even.add_self _) rfl (by omega) (by omega), hr])
    refine hf.injOn (Even.add_self _) hx (Submodule.smul_mem _ _ hm) (h.trans ?_)
    rw [map_smul, map_projBox, ← hf.coeff (K.contract_mem hx' le_rfl),
      hf.contract Even.zero hx' le_rfl, Nat.zero_add]
  edge_mem := edgeBox_mem hf F
  proj_edge e := by
    have hm := projBox_mem hf F (F.src e)
    have he := edgeBox_mem hf F e
    refine hf.injOn (F.dep_parity e) (IsEvenIso.act_mem hm he rfl (by omega) (by omega)) he ?_
    rw [hf.act hm he (Even.add_self _) (F.dep_parity e) rfl (by omega) (by omega), map_projBox,
      map_edgeBox, F.proj_edge]
  edge_proj e := by
    have hm := projBox_mem hf F (F.tgt e)
    have he := edgeBox_mem hf F e
    refine hf.injOn (F.dep_parity e) (K.act_mem he hm) he ?_
    rw [hf.act he hm (F.dep_parity e) (Even.add_self _) rfl (by omega) (by omega), map_projBox,
      map_edgeBox, F.edge_proj]
  orth e e' hs hne := by
    have he := edgeBox_mem hf F e
    have he' := edgeBox_mem hf F e'
    have hp := F.dep_parity e
    have hp' := F.dep_parity e'
    have hk : Even (F.dep (F.tgt e) + F.dep (F.tgt e')) := by
      rw [hs] at hp
      rw [Nat.even_iff] at hp hp' ⊢
      omega
    refine hf.eq_zero hk (IsEvenIso.act_mem (K.adj_mem he) he' (by omega) (by rw [hs]; omega)
      (by rw [hs]; omega)) ?_
    rw [hf.act (K.adj_mem he) he' hp hp' (by omega) (by rw [hs]; omega) (by rw [hs]; omega),
      hf.adj hp he, map_edgeBox, map_edgeBox, F.orth e e' hs hne]
  norm e := by
    have hm := projBox_mem hf F (F.tgt e)
    have he := edgeBox_mem hf F e
    have hp := F.dep_parity e
    refine hf.injOn (Even.add_self _) (IsEvenIso.act_mem (K.adj_mem he) he (by omega) (by omega)
      (by omega)) hm ?_
    rw [hf.act (K.adj_mem he) he hp hp (by omega) (by omega) (by omega), hf.adj hp he, map_edgeBox,
      map_projBox, F.norm]
  complete v := by
    have hm := projBox_mem hf F v
    have key : ∀ e ∈ ({e | F.src e = v} : Finset E), K.act (F.dep v + 1) (F.dep (F.tgt e))
        (edgeBox hf F e) (K.adj (edgeBox hf F e)) ∈ K.gr false (F.dep v + F.dep v + 2) ∧
        f false (F.dep v + F.dep v + 2) (K.act (F.dep v + 1) (F.dep (F.tgt e)) (edgeBox hf F e)
          (K.adj (edgeBox hf F e))) =
          K'.act (F.dep v + 1) (F.dep (F.tgt e)) (F.edge e) (K'.adj (F.edge e)) := by
      intro e hv
      obtain rfl : F.src e = v := (Finset.mem_filter.1 hv).2
      have he := edgeBox_mem hf F e
      have hp := F.dep_parity e
      refine ⟨IsEvenIso.act_mem he (K.adj_mem he) rfl (by omega) (by omega), ?_⟩
      rw [hf.act he (K.adj_mem he) hp hp rfl (by omega) (by omega), hf.adj hp he, map_edgeBox]
    refine hf.injOn ((Even.add_self _).add even_two)
      (Submodule.sum_mem _ fun e he => (key e he).1) (K.cup_mem hm (by omega)) ?_
    rw [map_sum, Finset.sum_congr rfl fun e he => (key e he).2, F.complete, hf.cup (Even.add_self _)
      hm (by omega), map_projBox]
  edge_rev e := by
    have he := edgeBox_mem hf F e
    have hr := edgeBox_mem hf F (F.rev e)
    have hp := F.dep_parity e
    rw [F.src_rev, F.tgt_rev] at hr
    have hd : F.dep (F.tgt e) + 1 + F.dep (F.src e) = F.dep (F.src e) + 1 + F.dep (F.tgt e) := by
      omega
    have hr' := map_edgeBox hf F (F.rev e)
    rw [F.src_rev, F.tgt_rev, hd] at hr'
    refine hf.injOn hp (hd ▸ hr) (Submodule.smul_mem _ _ (K.adj_mem he)) ?_
    rw [hr', map_smul, hf.adj hp he, map_edgeBox, F.edge_rev]

/-- The coefficients of boxes at walks agree. -/
theorem pair_transport {v : V} {l : List E} (hl : IsWalk F.src F.tgt v l) {m : ℕ} {X : W false}
    (hX : X ∈ K.gr false m) (hm : m = F.dep v + l.length + F.dep (endV F.tgt v l)) :
    (transport hf F).pair v l X = F.pair v l (f false m X) := by
  induction l generalizing v m X with
  | nil =>
    obtain rfl : m = F.dep v + F.dep v := hm
    have hX' : X ∈ K.gr false (0 + (F.dep v + F.dep v)) := by rwa [Nat.zero_add]
    rw [EdgeFrame.pair_nil, EdgeFrame.pair_nil]
    change _ * K.coeff (K.contract 0 (F.dep v) X) = _
    rw [← hf.coeff (K.contract_mem hX' le_rfl), hf.contract Even.zero hX' le_rfl, Nat.zero_add]
    rfl
  | cons e l ih =>
    have hp := F.parity hl
    obtain ⟨rfl, hl'⟩ := (isWalk_cons v e l).1 hl
    have he := K.adj_mem (edgeBox_mem hf F e)
    have hpe := F.dep_parity e
    rw [endV_cons, List.length_cons] at hm hp
    rw [EdgeFrame.pair_cons, EdgeFrame.pair_cons]
    change (transport hf F).pair (F.tgt e) l (K.act (F.dep (F.tgt e)) (F.dep (F.src e) + 1)
      (K.adj (edgeBox hf F e)) X) = _
    rw [ih hl' (m := F.dep (F.tgt e) + l.length + F.dep (endV F.tgt (F.tgt e) l))
      (IsEvenIso.act_mem he hX (by omega) (by omega) (by omega)) rfl,
      hf.act he hX hpe (hm ▸ hp) (by omega) (by omega) (by omega),
      hf.adj hpe (edgeBox_mem hf F e), map_edgeBox]

/-- The coefficients of boxes at loops agree. -/
theorem phi_transport {s : Bool} {v : V} {l : List E} (hl : IsWalk F.src F.tgt v l)
    (hv : endV F.tgt v l = v) (hs : s = shade false (F.dep v)) {y : W s}
    (hy : y ∈ K.gr s l.length) :
    (transport hf F).phi s v l y = F.phi s v l (f s l.length y) := by
  have hm := F.parity hl
  have hl2 : Even l.length := by
    rw [hv] at hm
    rw [Nat.even_iff] at hm ⊢
    omega
  have hp := projBox_mem hf F v
  have hX := K.ins_mem hs hy hp (Nat.le_add_right _ _)
  rw [EdgeFrame.phi_apply, EdgeFrame.phi_apply]
  change (transport hf F).pair v l (K.ins (F.dep v) y (projBox hf F v)) = _
  rw [pair_transport hf F hl hX (by rw [hv]; omega), hf.ins (Even.add_self _) hl2 hs hy hp
    (Nat.le_add_right _ _), map_projBox]

end EvenIso

section Planar

open SharedLemmas.PresentedBoxes BipartiteGraph
open ShadedPlanar (Colour Operations IsSubfactor)

universe u v w

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SubfactorCalculus W)

/-- The calculus of the planar algebra of a calculus. -/
abbrev boxCalculus : SubfactorCalculus (Tower fun c : Colour => K.gr c.1 (2 * c.2)) :=
  subfactorCalculus (isSubfactor_operations K)

/-- The component with `m` marked points of a family of boxes. -/
def component (s : Bool) (m : ℕ) : Tower (fun c : Colour => K.gr c.1 (2 * c.2)) s →ₗ[ℂ] W s :=
  (K.gr s (2 * (m / 2))).subtype ∘ₗ LinearMap.proj (m / 2)

/-- A box as a family of boxes. -/
abbrev single {s : Bool} {k : ℕ} (a : K.gr s (2 * k)) :
    Tower (fun c : Colour => K.gr c.1 (2 * c.2)) s :=
  towerSingle (P := fun c : Colour => K.gr c.1 (2 * c.2)) (c := (s, k)) a

variable {K}

/-- The component of a single box. -/
theorem component_single {s : Bool} {m k : ℕ} (hm : m = 2 * k) (a : K.gr s (2 * k)) :
    component K s m (single K a) = a := by
  have h : ∀ n, n = k → ((single K a n : K.gr s (2 * n)) : W s) = a := by
    rintro n rfl
    exact congrArg Subtype.val (Pi.single_eq_same (M := fun k => K.gr s (2 * k)) _ _)
  exact h _ (by omega)

/-- Components respect minima. -/
theorem component_cup {s : Bool} {m p : ℕ} {y} (hy : y ∈ (boxCalculus K).gr s m) (hp : p ≤ m) :
    component K s (m + 2) ((boxCalculus K).cup p y) = K.cup p (component K s m y) := by
  rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
  · simp
  · rw [component_single rfl]
    refine (congrArg _ (towerCup_single _ hp a)).trans
      ((component_single (m := 2 * k + 2) (k := k + 1) (by omega) _).trans ?_)
    show K.cup p (K.ins 0 (a : W s) (K.unit s)) = _
    rw [K.ins_unit a.2]

/-- Components respect maxima. -/
theorem component_cap {s : Bool} {m p : ℕ} {y} (hy : y ∈ (boxCalculus K).gr s (m + 2))
    (hp : p ≤ m) :
    component K s m ((boxCalculus K).cap p y) = K.cap p (component K s (m + 2) y) := by
  rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
  · simp
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain rfl : m = 2 * k := by omega
    rw [component_single hk]
    refine (congrArg _ (towerCap_single _ hp a)).trans
      ((component_single (m := 2 * k) (k := k) rfl _).trans ?_)
    show K.cap p (K.ins 0 (a : W s) (K.unit s)) = _
    rw [K.ins_unit a.2]

/-- Components respect insertions. -/
theorem component_ins {s t : Bool} {m j p : ℕ} {x y} (ht : t = shade s p)
    (hx : x ∈ (boxCalculus K).gr t j) (hy : y ∈ (boxCalculus K).gr s m) (hp : p ≤ m) :
    component K s (m + j) ((boxCalculus K).ins p x y) =
      K.ins p (component K t j x) (component K s m y) := by
  rcases tower_cases hx with rfl | ⟨i, a, rfl, rfl⟩
  · simp
  rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
  · simp
  rw [component_single rfl, component_single rfl]
  have h := towerIns_single (isSubfactor_operations K).toIsPlanarAlgebra hp
    (ht.trans (shade_eq_shade s p)) a b
  refine (congrArg (component K s (2 * k + 2 * i)) h).trans
    ((component_single (m := 2 * k + 2 * i) (k := k + i) (by omega) _).trans ?_)
  refine Eq.trans ?_ (congrArg (K.ins p (a : W t)) (K.ins_unit b.2))
  rfl

/-- Components respect the reflection. -/
theorem component_adj {s : Bool} {m : ℕ} {y} (hy : y ∈ (boxCalculus K).gr s m) :
    component K s m ((boxCalculus K).adj y) = K.adj (component K s m y) := by
  rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
  · simp
  · rw [component_single rfl]
    exact (congrArg _ (towerSingle_star _ (c := (s, k)) a).symm).trans (component_single rfl _)

/-- Components respect the empty diagram. -/
theorem component_unit (s : Bool) : component K s 0 ((boxCalculus K).unit s) = K.unit s :=
  component_single (m := 0) (k := 0) rfl _

/-- Components respect the coefficient of the empty diagram. -/
theorem coeff_component {s : Bool} {y} (hy : y ∈ (boxCalculus K).gr s 0) :
    K.coeff (component K s 0 y) = (boxCalculus K).coeff y := by
  have e := congrArg (fun z => K.coeff (component K s 0 z)) ((boxCalculus K).eq_coeff_smul hy)
  simp only [map_smul, component_unit, K.coeff_unit, smul_eq_mul, mul_one] at e
  exact e

/-- Every calculus agrees with that of its planar algebra in even degrees. -/
theorem isEvenIso : IsEvenIso (boxCalculus K) K (component K) where
  mem {s m y} hm hy := by
    obtain ⟨k, rfl⟩ := hm.two_dvd
    rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [component_single hk, hk]
      exact a.2
  eq_zero {s m y} _ hy h := by
    rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
    · rfl
    · rw [component_single hk] at h
      have h0 : a = 0 := Subtype.ext h
      rw [h0, map_zero]
  exists_eq {s m z} hm hz := by
    obtain ⟨k, rfl⟩ := hm.two_dvd
    exact ⟨single K ⟨z, hz⟩, towerSingle_mem (P := fun c : Colour => K.gr c.1 (2 * c.2))
      (c := (s, k)) ⟨z, hz⟩, component_single rfl _⟩
  cup _ := component_cup
  cap _ := component_cap
  ins _ _ := component_ins
  adj _ := component_adj
  coeff := coeff_component

variable {V : Type v} {E : Type w} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The coefficients at loops do not depend on the names of the darts. -/
theorem phi_relabel {E' : Type*} [Fintype E'] [DecidableEq E'] (F : EdgeFrame K V E) (e : E ≃ E')
    (src tgt : E' → V) (rev : E' → E') (hsrc : ∀ d, src (e d) = F.src d)
    (htgt : ∀ d, tgt (e d) = F.tgt d) (hrev : ∀ d, rev (e d) = e (F.rev d)) (s : Bool) (v : V)
    (l : List E) (y : W s) :
    (F.relabel e src tgt rev hsrc htgt hrev).phi s v (l.map e) y = F.phi s v l y := by
  have key : ∀ (l : List E) (v : V) (X : W false),
      (F.relabel e src tgt rev hsrc htgt hrev).pair v (l.map e) X = F.pair v l X := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons d l ih =>
      intro v X
      rw [List.map_cons, EdgeFrame.pair_cons, EdgeFrame.pair_cons]
      change (F.relabel e src tgt rev hsrc htgt hrev).pair (tgt (e d)) (l.map e)
        (K.act (F.dep (tgt (e d))) (F.dep (src (e d)) + 1) (K.adj (F.edge (e.symm (e d)))) X) = _
      rw [ih, hsrc, htgt, e.symm_apply_apply]
  exact key l v _

/-- The frame of a calculus as a frame of the calculus of its planar algebra, with the darts of the
multigraph. -/
def boxFrame (F : EdgeFrame K V E) [DecidableEq (multigraph F.dartGraph).Dart] :
    EdgeFrame (boxCalculus K) V (multigraph F.dartGraph).Dart :=
  (transport isEvenIso F).relabel (dartEquiv F.dartGraph) BipartiteMultigraph.Dart.src
    BipartiteMultigraph.Dart.dst BipartiteMultigraph.Dart.rev (fun _ => rfl) (fun _ => rfl)
    fun d => (dartEquiv_rev F.dartGraph d).symm

/-- The coefficients at a loop agree. -/
theorem phi_boxFrame (F : EdgeFrame K V E) [DecidableEq (multigraph F.dartGraph).Dart] {s : Bool}
    {k : ℕ} (y : K.gr s (2 * k)) {v : V} {l : List E} (hl : F.dartGraph.IsLoop s (2 * k) v l) :
    (boxFrame F).phi s v (l.map (dartEquiv F.dartGraph)) (single K y) = F.phi s v l y := by
  have hy : single K y ∈ (boxCalculus K).gr s l.length := by
    rw [hl.length_eq]
    exact towerSingle_mem (P := fun c : Colour => K.gr c.1 (2 * c.2)) (c := (s, k)) y
  refine (phi_relabel _ _ _ _ _ _ _ _ s v l _).trans ?_
  rw [phi_transport isEvenIso F hl.isWalk hl.endV_eq hl.col_eq.symm hy,
    component_single hl.length_eq]

end Planar

end Published.Links.FrameTransport
