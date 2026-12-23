/-
The localisation invariants of a torus-knot brane as connected graph sums.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.VertexNumber
import Canon.Lemmas.Homfly.FangZong.DivisorEquation
import Canon.Lemmas.Homfly.FangZong.GraphSum
import Canon.Lemmas.PowerSeries.Diagonal
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Localisation invariants as connected graph sums

A vertex of genus `h` with `m` flags carries `ħ^(2h-2+m)` and an edge of degree `k` carries
`q^(k-1)` next to the variable that counts the edges, which is afterwards put equal to `q`.  Then
the coefficient of `ħ^(2g-2+n) q^d` of the sum over connected bipartite graphs with `n` legs is
the invariant of genus `g` and degree `d`.

## Main definitions

* `GromovWitten.TorusKnotBrane.firstVertex`, `GromovWitten.TorusKnotBrane.secondVertex`: the series
  of the vertices.
* `GromovWitten.TorusKnotBrane.edgeSeries`: the series of an edge.

## Main results

* `GromovWitten.TorusKnotBrane.coeff_connectedSeries_eq`: the invariants.
-/

noncomputable section

open Finset BipartiteGraphSum

namespace GromovWitten.TorusKnotBrane

variable {P Q : ℕ}

/-- The number of a vertex with flags given as a multiset. -/
def vertexValue (P Q : ℕ) (α : Fin 2) (h : ℕ) (M : Multiset ℚ) : ℚ :=
  flagNumber h (tangentWeights P Q α) M.toList.get

/-- A vertex is its number, and depends only on the multiset of its flags. -/
theorem flagVertex_eq {g h : ℕ} (H : HasHodgeNumbers g) (hg : h ≤ g) (α : Fin 2) {ι : Type}
    [Fintype ι] (z : ι → ℚ) :
    flagVertex (tangentWeights P Q) α h z = vertexValue P Q α h ((univ : Finset ι).val.map z) := by
  obtain ⟨e, he⟩ := Homfly.TorusKnot.exists_equiv_of_map_eq
    (w' := ((univ : Finset ι).val.map z).toList.get)
    (show (univ : Finset ι).val.map z = _ by
      rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList])
  rw [vertexValue, flagVertex, H.markedVertexContribution_eq hg,
    ← flagNumber_comp_equiv h _ ((Fintype.equivFin ι).symm.trans e)]
  exact congrArg (flagNumber h _) (funext fun j => (he _).symm)

/-- The series in `ħ` of a vertex with flags `M`: the genus `h` comes with `ħ^(2h-2+m)`. -/
def vertexSeries (P Q : ℕ) (K : Type*) [Field K] [Algebra ℚ K] (α : Fin 2) (M : Multiset ℚ) :
    LaurentSeries K :=
  if M = 0 then 0 else
    HahnSeries.single ((M.card : ℤ) - 2) 1 * HahnSeries.ofPowerSeries ℤ K
      (PowerSeries.expand 2 two_ne_zero
        (PowerSeries.mk fun h => algebraMap ℚ K (vertexValue P Q α h M)))

variable (P Q) (K : Type*) [Field K] [Algebra ℚ K] (N : ℕ)

/-- The flag at the fixed point `α` of an edge whose degree is one more than its datum. -/
def edgeFlag (α : Fin 2) (k : Fin N) : ℚ :=
  tangentWeights P Q α 0 / ((k : ℕ) + 1 : ℕ)

/-- The vertices at `p₀`. -/
def firstVertex (Z : Multiset ℚ) (D : Multiset (Fin N)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.C (vertexSeries P Q K 0 (Z + D.map (edgeFlag P Q N 0)))

/-- The vertices at `p₁`. -/
def secondVertex (D : Multiset (Fin N)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.C (vertexSeries P Q K 1 (D.map (edgeFlag P Q N 1)))

/-- An edge, `q` counting one less than the degree. -/
def edgeSeries (k : Fin N) : PowerSeries (LaurentSeries K) :=
  PowerSeries.monomial (k : ℕ) (HahnSeries.C (algebraMap ℚ K
    (edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1) (tangentWeights P Q 0 2)
      (-1) (-1) ((k : ℕ) + 1))))

/-- Nothing at `p₀` has no weight. -/
theorem firstVertex_zero : firstVertex P Q K N 0 0 = 0 := by simp [firstVertex, vertexSeries]

/-- Nothing at `p₁` has no weight. -/
theorem secondVertex_zero : secondVertex P Q K N 0 = 0 := by simp [secondVertex, vertexSeries]

variable {P Q}

/-- The product of the series of some vertices. -/
theorem prod_vertexSeries {V : Type*} [Fintype V] (α : V → Fin 2) (M : V → Multiset ℚ)
    (hM : ∀ v, M v ≠ 0) :
    ∏ v, vertexSeries P Q K (α v) (M v) =
      HahnSeries.single (∑ v, (((M v).card : ℤ) - 2)) 1 * HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.expand 2 two_ne_zero (∏ v,
          PowerSeries.mk fun h => algebraMap ℚ K (vertexValue P Q (α v) h (M v)))) := by
  classical
  have h1 : ∀ v, vertexSeries P Q K (α v) (M v) =
      HahnSeries.single (((M v).card : ℤ) - 2) 1 * HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.expand 2 two_ne_zero
          (PowerSeries.mk fun h => algebraMap ℚ K (vertexValue P Q (α v) h (M v)))) :=
    fun v => if_neg (hM v)
  simp only [h1, prod_mul_distrib, ← map_prod]
  congr 1
  induction (univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [prod_insert ha, sum_insert ha, ih, HahnSeries.single_mul_single,
      one_mul]

/-- The coefficients of such a product are the sums over the genera of the vertices. -/
theorem coeff_prod_vertexSeries {V : Type*} [Fintype V] [DecidableEq V] (α : V → Fin 2)
    (M : V → Multiset ℚ) (hM : ∀ v, M v ≠ 0) {s : ℤ} (G : ℕ)
    (hs : s = 2 * (G : ℤ) + ∑ v, (((M v).card : ℤ) - 2)) :
    (∏ v, vertexSeries P Q K (α v) (M v)).coeff s =
      ∑ g ∈ finsuppAntidiag (univ : Finset V) G,
        ∏ v, algebraMap ℚ K (vertexValue P Q (α v) (g v) (M v)) := by
  rw [prod_vertexSeries K α M hM, hs, HahnSeries.coeff_single_mul_add, one_mul,
    show 2 * (G : ℤ) = ((2 * G : ℕ) : ℤ) by push_cast; rfl,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_mul, PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]

/-- The other powers of `ħ` are absent. -/
theorem coeff_prod_vertexSeries_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (α : V → Fin 2)
    (M : V → Multiset ℚ) (hM : ∀ v, M v ≠ 0) {s : ℤ}
    (hs : ∀ G : ℕ, s ≠ 2 * (G : ℤ) + ∑ v, (((M v).card : ℤ) - 2)) :
    (∏ v, vertexSeries P Q K (α v) (M v)).coeff s = 0 := by
  rw [prod_vertexSeries K α M hM]
  generalize hx : PowerSeries.expand 2 two_ne_zero (∏ v,
    PowerSeries.mk fun h => algebraMap ℚ K (vertexValue P Q (α v) h (M v))) = x
  rw [show s = (s - ∑ v, (((M v).card : ℤ) - 2)) + ∑ v, (((M v).card : ℤ) - 2) by ring,
    HahnSeries.coeff_single_mul_add, one_mul, ← hx]
  generalize ha : s - ∑ v, (((M v).card : ℤ) - 2) = a
  rcases Int.lt_or_le a 0 with h | h
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    simp only [Set.mem_range]
    rintro ⟨n, hn⟩
    simp at hn
    omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_of_not_dvd]
    rintro ⟨G, rfl⟩
    exact hs G (by push_cast at hn; linarith)

/-! ### Graphs of fixed maps and connected graphs -/

variable {g d n a b e : ℕ}

/-- The connectedness of a fixed graph is that from a leg. -/
theorem connected_iff_isConnectedFrom {D : Type*} (ends : Fin e → Fin a × Fin b)
    (G : Graph (Fin n) (Fin e) (Fin a) (Fin b) D)
    (hsrc : ∀ x, G.src x = (ends x).1) (htgt : ∀ x, G.tgt x = (ends x).2) (i : Fin n) :
    (incidenceGraph ends).Connected ↔ G.IsConnectedFrom i := by
  have hadj : ∀ x, (incidenceGraph ends).Adj (.inl (G.src x)) (.inr (G.tgt x)) := fun x => by
    simp only [incidenceGraph, SimpleGraph.fromRel_adj, hsrc, htgt]
    exact ⟨Sum.inl_ne_inr, .inl ⟨x, rfl, rfl⟩⟩
  constructor
  · intro hc S T hclosed hi
    let p : Fin a ⊕ Fin b → Prop := Sum.elim (· ∈ S) (· ∈ T)
    have step : ∀ x y, (incidenceGraph ends).Adj x y → (p x ↔ p y) := fun x y hxy => by
      simp only [incidenceGraph, SimpleGraph.fromRel_adj] at hxy
      rcases hxy.2 with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · simpa [p, hsrc, htgt] using hclosed k
      · simpa [p, hsrc, htgt] using (hclosed k).symm
    have hall : ∀ x, p x := fun x => by
      have hr := hc.preconnected (.inl (G.leg i)) x
      obtain ⟨w⟩ := hr
      exact SimpleGraph.Walk.rec (motive := fun u v _ => p u → p v) (fun h => h)
        (fun hxy _ ih h => ih ((step _ _ hxy).1 h)) w hi
    exact ⟨Set.eq_univ_of_forall fun v => hall (.inl v),
      Set.eq_univ_of_forall fun u => hall (.inr u)⟩
  · intro hc
    obtain ⟨hS, hT⟩ := hc {v | (incidenceGraph ends).Reachable (.inl (G.leg i)) (.inl v)}
      {u | (incidenceGraph ends).Reachable (.inl (G.leg i)) (.inr u)}
      (fun x => ⟨fun h => h.trans (hadj x).reachable, fun h => h.trans (hadj x).symm.reachable⟩)
      (SimpleGraph.Reachable.refl _)
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl (G.leg i), ?_⟩
    rintro (v | u)
    · exact Set.eq_univ_iff_forall.1 hS v
    · exact Set.eq_univ_iff_forall.1 hT u

/-- A connected fixed graph has at most one vertex more than edges. -/
theorem card_le_of_connected (ends : Fin e → Fin a × Fin b) (h : (incidenceGraph ends).Connected) :
    a + b ≤ e + 1 := by
  classical
  have h1 := h.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (incidenceGraph ends).edgeSet ≤ e := by
    have hsub : (incidenceGraph ends).edgeSet ⊆
        Set.range fun x : Fin e => s(Sum.inl (ends x).1, Sum.inr (ends x).2) := by
      rintro z hz
      induction z using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, incidenceGraph, SimpleGraph.fromRel_adj] at hz
        rcases hz.2 with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
        · exact ⟨k, rfl⟩
        · exact ⟨k, Sym2.eq_swap⟩
    exact ((Nat.card_mono (Set.finite_range _) hsub).trans (Finite.card_range_le _)).trans
      (Nat.card_fin e).le
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at h1
  omega

variable {D : Type*} (G : Graph (Fin n) (Fin e) (Fin a) (Fin b) D) {i : Fin n}

/-- A connected graph has at most one vertex more than edges, and one at `p₀`. -/
theorem card_le_of_isConnectedFrom (h : G.IsConnectedFrom i) : a + b ≤ e + 1 ∧ 0 < a := by
  refine ⟨?_, (G.leg i).pos⟩
  exact card_le_of_connected (fun x => (G.src x, G.tgt x))
    ((connected_iff_isConnectedFrom _ G (fun _ => rfl) (fun _ => rfl) i).2 h)

/-- In a connected graph every vertex at `p₀` has a leg or an edge. -/
theorem exists_incident_left (h : G.IsConnectedFrom i) (v : Fin a) :
    (∃ x, G.leg x = v) ∨ ∃ x, G.src x = v := by
  by_contra hne
  push Not at hne
  obtain ⟨hS, -⟩ := h {v' | v' ≠ v} Set.univ (fun x => by simp [hne.2 x]) (hne.1 i)
  exact Set.eq_univ_iff_forall.1 hS v rfl

/-- In a connected graph every vertex at `p₁` has an edge. -/
theorem exists_incident_right (h : G.IsConnectedFrom i) (u : Fin b) : ∃ x, G.tgt x = u := by
  by_contra hne
  push Not at hne
  obtain ⟨-, hT⟩ := h Set.univ {u' | u' ≠ u} (fun x => by simp [hne x]) (Set.mem_univ _)
  exact Set.eq_univ_iff_forall.1 hT u rfl

/-- The values at the vertices count the values. -/
theorem sum_card_legsAt {X V γ : Type*} [Fintype X] [Fintype V] (w : X → γ) (f : X → V) :
    ∑ v, (legsAt w f v).card = Fintype.card X := by
  classical
  simp only [legsAt, Multiset.card_map]
  exact (card_eq_sum_card_fiberwise fun x _ => mem_univ (f x)).symm

/-- The values over the labels at a vertex. -/
theorem map_univ_subtype {X V γ : Type*} [Fintype X] [DecidableEq V] (w : X → γ) (f : X → V)
    (v : V) :
    (univ : Finset {x // f x = v}).val.map (fun x : {x // f x = v} => w x.1) = legsAt w f v := by
  classical
  rw [legsAt, show (fun x : {x // f x = v} => w x.1) = w ∘ (Function.Embedding.subtype _) from rfl,
    ← Multiset.map_map, ← map_val]
  refine congrArg _ (congrArg _ (Finset.ext fun x => ?_))
  simp

/-- The flags at a vertex of a graph. -/
def flagsAt (N : ℕ) (P Q : ℕ) (z : Fin n → ℚ) (G : Graph (Fin n) (Fin e) (Fin a) (Fin b) (Fin N)) :
    Fin a ⊕ Fin b → Multiset ℚ :=
  Sum.elim (fun v => legsAt z G.leg v + (legsAt G.deg G.src v).map (edgeFlag P Q N 0))
    fun u => (legsAt G.deg G.tgt u).map (edgeFlag P Q N 1)

/-- The side of a vertex. -/
def sideOf : Fin a ⊕ Fin b → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1

variable {N}

/-- The genus carried by the vertices of a fixed graph of the shape of a connected graph. -/
theorem coeff_coeff_weight (z : Fin n → ℚ) (G : Graph (Fin n) (Fin e) (Fin a) (Fin b) (Fin N))
    (j : ℕ) :
    PowerSeries.coeff j (weight (firstVertex P Q K N) (secondVertex P Q K N) (edgeSeries P Q K N) z G) =
      if ∑ x, (G.deg x : ℕ) = j then
        (∏ v, vertexSeries P Q K (sideOf v) (flagsAt N P Q z G v)) * HahnSeries.C (∏ x,
          algebraMap ℚ K (edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1)
            (tangentWeights P Q 0 2) (-1) (-1) ((G.deg x : ℕ) + 1))) else 0 := by
  simp only [weight, firstVertex, secondVertex, edgeSeries, ← map_prod, ← map_mul,
    PowerSeries.prod_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial,
    Fintype.prod_sum_type, sideOf, flagsAt, Sum.elim_inl, Sum.elim_inr, eq_comm (a := j)]
  split_ifs <;> simp

/-- **One count of vertices and edges.** -/
theorem coeff_sum_connected (H : HasHodgeNumbers g) (P Q : ℕ) (z : Fin n → ℚ) (i : Fin n)
    (hN : d ≤ N) {j : ℕ}
    (hj : e + j = d) :
    (PowerSeries.coeff j (connectedSum (firstVertex P Q K N) (secondVertex P Q K N)
      (edgeSeries P Q K N) (E := Fin e) (A := Fin a) (B := Fin b) i z)).coeff
        (2 * (g : ℤ) - 2 + n) =
      algebraMap ℚ K (∑ Γ : FixedGraph g d n a b e, Γ.weight (tangentWeights P Q) z) := by
  classical
  simp only [connectedSum, map_sum, HahnSeries.coeff_sum, coeff_coeff_weight,
    apply_ite (fun x : LaurentSeries K => x.coeff (2 * (g : ℤ) - 2 + n)),
    HahnSeries.coeff_zero]
  rw [← sum_filter]
  have hM : ∀ G : Graph (Fin n) (Fin e) (Fin a) (Fin b) (Fin N), G.IsConnectedFrom i →
      ∀ v, flagsAt N P Q z G v ≠ 0 := by
    rintro G hG (v | u)
    · rcases exists_incident_left G hG v with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
        simp only [flagsAt, Sum.elim_inl, ne_eq, add_eq_zero, Multiset.map_eq_zero, legsAt,
          val_eq_zero, not_and, ← Finset.not_nonempty_iff_eq_empty]
      · exact fun h => (h ⟨x, by simp [hx]⟩).elim
      · exact fun _ h => h ⟨x, by simp [hx]⟩
    · obtain ⟨x, hx⟩ := exists_incident_right G hG u
      simp only [flagsAt, Sum.elim_inr, ne_eq, Multiset.map_eq_zero, legsAt, val_eq_zero,
        ← Finset.not_nonempty_iff_eq_empty, not_not]
      exact ⟨x, by simp [hx]⟩
  have hcard : ∀ G : Graph (Fin n) (Fin e) (Fin a) (Fin b) (Fin N),
      ∑ v, (((flagsAt N P Q z G v).card : ℤ) - 2) = n + 2 * e - 2 * (a + b) := fun G => by
    have h1 := sum_card_legsAt z G.leg
    have h2 := sum_card_legsAt G.deg G.src
    have h3 := sum_card_legsAt G.deg G.tgt
    simp only [Fintype.card_fin] at h1 h2 h3
    rw [Fintype.sum_sum_type]
    simp only [flagsAt, Sum.elim_inl, Sum.elim_inr, Multiset.card_add, Multiset.card_map,
      Nat.cast_add, sum_sub_distrib, sum_add_distrib, ← Nat.cast_sum, h1, h2, h3, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  by_cases hge : e + 1 ≤ g + a + b
  swap
  · rw [sum_eq_zero fun G hG => ?_, sum_eq_zero]
    · intro Γ _
      have := Γ.genus_eq
      omega
    · simp only [mem_filter] at hG
      rw [HahnSeries.C_apply, mul_comm, HahnSeries.coeff_single_zero_mul,
        coeff_prod_vertexSeries_eq_zero K _ _ (hM G hG.1.2) fun G' h => ?_, mul_zero]
      rw [hcard G] at h
      omega
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, g + a + b = G₀ + (e + 1) :=
    ⟨g + a + b - (e + 1), (Nat.sub_add_cancel hge).symm⟩
  refine (sum_congr rfl (g := fun G => ∑ gv ∈ finsuppAntidiag (univ : Finset (Fin a ⊕ Fin b)) G₀,
      algebraMap ℚ K ((∏ x, edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1)
        (tangentWeights P Q 0 2) (-1) (-1) ((G.deg x : ℕ) + 1)) *
          ∏ v, vertexValue P Q (sideOf v) (gv v) (flagsAt N P Q z G v))) fun G hG => ?_).trans ?_
  · simp only [mem_filter] at hG
    rw [HahnSeries.C_apply, mul_comm, HahnSeries.coeff_single_zero_mul,
      coeff_prod_vertexSeries K _ _ (hM G hG.1.2) G₀ (by rw [hcard G]; omega), mul_sum]
    simp only [map_mul, map_prod]
  rw [sum_sigma']
  refine sum_bij (fun x hx => (⟨fun v => ⟨x.2 v, ?_⟩, fun y => (x.1.src y, x.1.tgt y),
    fun y => ⟨(x.1.deg y : ℕ) + 1, ?_⟩, x.1.leg, ?_, fun y => Nat.succ_pos _, ?_, ?_⟩ :
      FixedGraph g d n a b e)) ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_filter, mem_finsuppAntidiag] at hx
    have h1 : x.2 v ≤ G₀ := hx.2.1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
    have h2 := card_le_of_isConnectedFrom x.1 hx.1.1.2
    omega
  · simp only [mem_sigma, mem_filter, mem_finsuppAntidiag] at hx
    have h1 : (x.1.deg y : ℕ) ≤ ∑ y, (x.1.deg y : ℕ) :=
      single_le_sum (f := fun y => (x.1.deg y : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ y)
    have h2 : 0 < e := y.pos
    omega
  · simp only [mem_sigma, mem_filter] at hx
    exact (connected_iff_isConnectedFrom _ x.1 (fun _ => rfl) (fun _ => rfl) i).2 hx.1.1.2
  · simp only [mem_sigma, mem_filter] at hx
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · simp only [mem_sigma, mem_filter, mem_finsuppAntidiag] at hx
    simp only [hx.2.1]
    omega
  · exact fun x hx => mem_univ _
  · rintro ⟨G, gv⟩ hx ⟨G', gv'⟩ hx' h
    simp only [FixedGraph.mk.injEq, funext_iff, Prod.ext_iff, Fin.ext_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain rfl : G = G' := graphEquivProd.injective (by
      simp only [graphEquivProd, Equiv.coe_fn_mk, Prod.mk.injEq, funext_iff]
      exact ⟨fun y => Fin.ext (h4 y), fun y => Fin.ext (h2 y).1, fun y => Fin.ext (h2 y).2,
        fun y => Fin.ext (Nat.succ_injective (h3 y))⟩)
    exact Sigma.ext rfl (heq_of_eq (Finsupp.ext h1))
  · intro Γ _
    obtain ⟨hc, hpos, hdeg, hgen⟩ := And.intro Γ.connected (And.intro Γ.degree_pos
      (And.intro Γ.degree_sum Γ.genus_eq))
    have hlt : ∀ y, (Γ.degree y : ℕ) - 1 < N := fun y => by
      have := (Γ.degree y).isLt; have := hpos y; omega
    let G : Graph (Fin n) (Fin e) (Fin a) (Fin b) (Fin N) :=
      ⟨Γ.leg, fun y => (Γ.ends y).1, fun y => (Γ.ends y).2, fun y => ⟨_, hlt y⟩⟩
    refine ⟨⟨G, Finsupp.equivFunOnFinite.symm fun v => (Γ.genus v : ℕ)⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_filter, mem_finsuppAntidiag, mem_univ, true_and,
        Finsupp.coe_equivFunOnFinite_symm, subset_univ, and_true]
      refine ⟨⟨(connected_iff_isConnectedFrom Γ.ends G (fun _ => rfl) (fun _ => rfl) i).1 hc, ?_⟩,
        by omega⟩
      have h : ∑ y, ((Γ.degree y : ℕ) - 1) + e = ∑ y, (Γ.degree y : ℕ) := by
        conv_rhs => rw [← sum_congr rfl fun y _ => Nat.sub_add_cancel (hpos y), sum_add_distrib]
        simp
      show ∑ y, ((Γ.degree y : ℕ) - 1) = j
      omega
    · rcases Γ with ⟨gen, ends, deg, leg, -, -, -, -⟩
      simp only [FixedGraph.mk.injEq, funext_iff, Fin.ext_iff, Finsupp.coe_equivFunOnFinite_symm]
      simp only [G, Nat.sub_add_cancel (hpos _), implies_true, and_self]
  · intro x hx
    have hle : ∀ v, x.2 v ≤ g := fun v => by
      simp only [mem_sigma, mem_filter, mem_finsuppAntidiag] at hx
      have h1 : x.2 v ≤ G₀ := hx.2.1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
      have h2 := (card_le_of_isConnectedFrom x.1 hx.1.1.2).1
      omega
    refine congrArg _ ?_
    simp only [FixedGraph.weight, Pi.zero_apply, Fintype.prod_sum_type, sideOf, flagsAt,
      Sum.elim_inl, Sum.elim_inr, mul_assoc]
    refine congrArg₂ (· * ·) (Fintype.prod_congr _ _ fun y => rfl)
      (congrArg₂ (· * ·) (Fintype.prod_congr _ _ fun v => ?_) (Fintype.prod_congr _ _ fun u => ?_))
    · refine Eq.trans ?_ (flagVertex_eq H (hle _) _ _).symm
      refine congrArg _ ?_
      rw [← univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
        Multiset.map_map, Multiset.map_map]
      refine congrArg₂ (· + ·) (map_univ_subtype z x.1.leg v).symm ?_
      rw [← map_univ_subtype x.1.deg x.1.src v, Multiset.map_map]
      rfl
    · refine Eq.trans ?_ (flagVertex_eq H (hle _) _ _).symm
      refine congrArg _ ?_
      rw [← map_univ_subtype x.1.deg x.1.tgt u, Multiset.map_map]
      rfl

/-- **The invariants are the coefficients of the sums over connected graphs.** -/
theorem coeff_connectedSeries_eq (H : HasHodgeNumbers g) (P Q : ℕ) (z : Fin n → ℚ) (i : Fin n)
    (hN : d ≤ N) :
    (PowerSeries.coeff d (PowerSeries.diagonal (connectedSeries (firstVertex P Q K N)
      (secondVertex P Q K N) (edgeSeries P Q K N) i z))).coeff (2 * (g : ℤ) - 2 + n) =
      algebraMap ℚ K (closedGraphSum P Q g d 1 [] n z) := by
  classical
  rw [PowerSeries.coeff_diagonal, closedGraphSum_nil, map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun e j => PowerSeries.coeff j (PowerSeries.coeff e
      (connectedSeries (firstVertex P Q K N) (secondVertex P Q K N) (edgeSeries P Q K N) i z))),
    HahnSeries.coeff_sum]
  refine sum_congr rfl fun e he => ?_
  have hj : e + (d - e) = d := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 he))
  set F : ℕ → ℕ → K := fun a b => algebraMap ℚ K
    ((∑ Γ : FixedGraph g d n a b e, Γ.weight (tangentWeights P Q) z) /
      ((a.factorial * b.factorial * e.factorial : ℕ) : ℚ)) with hF
  have hzero : ∀ a b, e + 1 < a + b ∨ a = 0 → F a b = 0 := fun a b h => by
    rw [hF]
    simp only
    rw [sum_eq_zero fun Γ _ => ?_, zero_div, map_zero]
    rcases h with h | rfl
    · exact absurd (card_le_of_connected Γ.ends Γ.connected) (by omega)
    · exact (Γ.leg i).elim0
  simp only [connectedSeries, PowerSeries.coeff_mk, Fintype.card_fin, map_sum,
    HahnSeries.coeff_sum]
  have hterm : ∀ a b, (PowerSeries.coeff (d - e) (connectedCoeff (firstVertex P Q K N)
      (secondVertex P Q K N) (edgeSeries P Q K N) i z e a b)).coeff (2 * (g : ℤ) - 2 + n) =
        F a b := fun a b => by
    simp only [hF]
    rw [connectedCoeff, symFactor,
      show (algebraMap ℚ (PowerSeries (LaurentSeries K))
        ((e.factorial : ℚ) * a.factorial * b.factorial)⁻¹) =
          PowerSeries.C (HahnSeries.C (algebraMap ℚ K
            ((a.factorial * b.factorial * e.factorial : ℕ) : ℚ)⁻¹)) from ?_,
      PowerSeries.coeff_C_mul, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
      coeff_sum_connected K H P Q z i hN hj, div_eq_inv_mul, map_mul]
    rw [show ((e.factorial : ℚ) * a.factorial * b.factorial) =
      (a.factorial * b.factorial * e.factorial : ℕ) by push_cast; ring]
    exact (DFunLike.congr_fun (RingHom.ext_rat
      ((PowerSeries.C.comp HahnSeries.C).comp (algebraMap ℚ K))
      (algebraMap ℚ (PowerSeries (LaurentSeries K)))) _).symm
  simp only [hterm]
  rw [← sum_product', ← sum_product']
  refine sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
  · intro x hx hx'
    simp only [mem_product, mem_range] at hx hx'
    exact hzero _ _ (by have := i.pos; omega)
  · intro x hx hx'
    simp only [mem_product, mem_range] at hx hx'
    exact hzero _ _ (by have := i.pos; omega)

end GromovWitten.TorusKnotBrane
