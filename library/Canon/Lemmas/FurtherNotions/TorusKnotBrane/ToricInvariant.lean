/-
The closed invariants of the brane as values of the invariants of the resolved conifold.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.FixedIntegral
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.ToricGraph
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Nat.Choose.Sum

/-!
# The invariants of the resolved conifold at the weights of the circle

A decorated localisation graph of the resolved conifold is a bipartite graph of the circle with a
set of the numbers of its vertices, those at `p₀`, and a direction of each edge.  So the sum over
the bipartite graphs is the sum over the localisation graphs at the weights of the circle.

## Main definitions

* `FurtherNotions.TorusKnotBrane.datumGraph`: the localisation graph of such data.

## Main results

* `FurtherNotions.TorusKnotBrane.datumGraph_bijective`: every graph is given by unique data.
* `FurtherNotions.TorusKnotBrane.hasValue_descendantInvariant`: the closed invariants are the values of
  the descendant invariants.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane FurtherTheory.TorusKnotBrane
open GromovWitten.ToricTriangulation

namespace FurtherNotions.TorusKnotBrane

variable {K : Type*} [Field K] [Algebra ℚ K] {P Q g d a b e V : ℕ} {v : K}

/-- The numbering with the set `S` of the numbers of the vertices at `p₀`. -/
abbrev numbering (S : Finset (Fin V)) : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin V :=
  finSumEquivOfFinset rfl rfl

/-- The fixed points of the vertices. -/
theorem vertexPlace_numbering (S : Finset (Fin V)) (v : Fin V) :
    vertexPlace ((numbering S).symm v) = if v ∈ S then 0 else 1 := by
  obtain ⟨u, rfl⟩ := (numbering S).surjective v
  rw [Equiv.symm_apply_apply]
  rcases u with u | u
  · exact (if_pos (orderEmbOfFin_mem S rfl u)).symm
  · exact (if_neg (mem_compl.1 (orderEmbOfFin_mem Sᶜ rfl u))).symm

/-- A localisation graph determines the bipartite graph, the numbering and the directions. -/
theorem toricGraph_injective {S S' : Finset (Fin V)} {Γ : FixedGraph g d 0 S.card Sᶜ.card e}
    {Γ' : FixedGraph g d 0 S'.card S'ᶜ.card e} {he : 0 < e} {o o' : Fin e → Bool}
    (h : toricGraph (numbering S) Γ he o = toricGraph (numbering S') Γ' he o') :
    (⟨S, Γ, o⟩ : Σ S : Finset (Fin V), FixedGraph g d 0 S.card Sᶜ.card e × (Fin e → Bool)) =
      ⟨S', Γ', o'⟩ := by
  obtain ⟨-, -, hp, hg, hv, -, hk⟩ := LocalizationGraph.mk.inj h
  obtain rfl : S = S' := Finset.ext fun v => by
    have h : vertexPlace ((numbering S).symm v) = vertexPlace ((numbering S').symm v) :=
      congrFun (eq_of_heq hp) v
    rw [vertexPlace_numbering, vertexPlace_numbering] at h
    by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ S' <;> simp_all
  have hv' : ∀ i β, endOf Γ i (β ^^ o i) = endOf Γ' i (β ^^ o' i) := fun i β =>
    (numbering S).injective (congrFun (congrFun (eq_of_heq hv) i) β)
  obtain rfl : o = o' := funext fun i => by
    simpa using (eq_endBit Γ rfl).trans
      ((congrArg endBit (hv' i false)).trans (eq_endBit Γ' rfl).symm)
  have he : ∀ i β, endOf Γ i β = endOf Γ' i β := fun i β => by simpa using hv' i (β ^^ o i)
  have hg' : ∀ u, Γ.genus u = Γ'.genus u := fun u => Fin.ext (by
    simpa using congrFun (eq_of_heq hg) (numbering S u))
  have hk' : ∀ i, Γ.degree i = Γ'.degree i := fun i => Fin.ext (congrFun (eq_of_heq hk) i)
  have hΓ : Γ = Γ' := by
    cases Γ
    cases Γ'
    simp only [FixedGraph.mk.injEq]
    exact ⟨funext hg', funext fun i => Prod.ext (Sum.inl_injective (he i false))
      (Sum.inr_injective (he i true)), funext hk', Subsingleton.elim _ _⟩
  rw [hΓ]

/-- An edge joins the two fixed points, along the second sides of both triangles. -/
theorem exists_direction (L : resolvedConifold.LocalizationGraph) (i : Fin L.numEdges) :
    (∃ β, L.place (L.endVertex i β) = triangle 0 ∧ L.place (L.endVertex i !β) = triangle 1) ∧
      ∀ β, L.endAxis i β = 1 := by
  have h : L.side i = conifoldCurve ∨ L.side i = conifoldCurve.swap :=
    GopakumarVafa.interiorSide_eq_or _
  have h1 : (L.place (L.endVertex i false), L.endAxis i false) = (L.side i).source := rfl
  have h2 : (L.place (L.endVertex i true), L.endAxis i true) = (L.side i).target := rfl
  rcases h with h | h <;> rw [h] at h1 h2 <;> rw [Prod.ext_iff] at h1 h2
  · exact ⟨⟨false, h1.1, h2.1⟩, fun β => by cases β; exacts [h1.2, h2.2]⟩
  · exact ⟨⟨true, h2.1, h1.1⟩, fun β => by cases β; exacts [h1.2, h2.2]⟩

/-- Every localisation graph comes from a bipartite graph. -/
theorem exists_toricGraph_eq (L : resolvedConifold.LocalizationGraph) (hg : L.totalGenus = g)
    (hc : L.curveClass = conifoldClass d) :
    ∃ (S : Finset (Fin L.numVertices)) (Γ : FixedGraph g d 0 S.card Sᶜ.card L.numEdges)
      (o : Fin L.numEdges → Bool), toricGraph (numbering S) Γ L.numEdges_pos o = L := by
  have hdeg := StatementNotions.GromovWitten.sum_degree_eq hc
  have hV := StatementNotions.GromovWitten.numVertices_le_numEdges_add_one L
  have hp := fun i => (exists_direction L i).1
  choose o h0 h1 using hp
  let S : Finset (Fin L.numVertices) := univ.filter fun v => L.place v = triangle 0
  have h2 : (0 : Fin 2) ≠ 1 := by decide
  have hpl : ∀ v, L.place v = triangle (vertexPlace ((numbering S).symm v)) := fun v => by
    rw [vertexPlace_numbering]
    split_ifs with h
    · exact (mem_filter.1 h).2
    · exact (show ∀ α : Fin 2, α ≠ 0 → α = 1 by decide) (L.place v) fun h' =>
        h (mem_filter.2 ⟨mem_univ _, h'⟩)
  have hends : ∀ i, ∃ p : Fin S.card × Fin Sᶜ.card,
      numbering S (Sum.inl p.1) = L.endVertex i (o i) ∧
        numbering S (Sum.inr p.2) = L.endVertex i !o i := fun i => by
    have h3 := (hpl _).symm.trans (h0 i)
    have h4 := (hpl _).symm.trans (h1 i)
    obtain ⟨u | u, hu⟩ := (numbering S).surjective (L.endVertex i (o i)) <;>
      obtain ⟨w | w, hw⟩ := (numbering S).surjective (L.endVertex i !o i) <;>
      rw [← hu, Equiv.symm_apply_apply] at h3 <;> rw [← hw, Equiv.symm_apply_apply] at h4
    exacts [absurd h4 h2, ⟨(u, w), hu, hw⟩, absurd h3 h2.symm, absurd h3 h2.symm]
  choose ends he0 he1 using hends
  have hle : ∀ v, L.genus v ≤ g := fun v => by
    have h3 := single_le_sum (fun v _ => Nat.zero_le (L.genus v)) (mem_univ v)
    have h4 : (∑ v, L.genus v) + L.numEdges + 1 - L.numVertices = g := hg
    omega
  have hle' : ∀ i, L.degree i ≤ d := fun i => hdeg ▸
    single_le_sum (fun i _ => Nat.zero_le (L.degree i)) (mem_univ i)
  have hs0 : ∀ i, (numbering S).symm (L.endVertex i (o i)) = Sum.inl (ends i).1 := fun i => by
    rw [← he0, Equiv.symm_apply_apply]
  have hs1 : ∀ i, (numbering S).symm (L.endVertex i !o i) = Sum.inr (ends i).2 := fun i => by
    rw [← he1, Equiv.symm_apply_apply]
  have hcon : ∀ v w, (incidenceGraph ends).Reachable ((numbering S).symm v)
      ((numbering S).symm w) := fun v w => by
    induction L.connected v w with
    | rel v w h =>
      obtain ⟨i, rfl, rfl⟩ := h
      have h3 : (incidenceGraph ends).Adj (Sum.inl (ends i).1) (Sum.inr (ends i).2) :=
        ⟨Sum.inl_ne_inr, .inl ⟨i, rfl, rfl⟩⟩
      have h4 := hs0 i
      have h5 := hs1 i
      cases ho : o i <;> rw [ho] at h4 h5
      · exact h4 ▸ h5 ▸ h3.reachable
      · exact h4 ▸ h5 ▸ h3.symm.reachable
    | refl v => exact .refl _
    | symm v w _ h => exact h.symm
    | trans u v w _ _ h h' => exact h.trans h'
  let Γ : FixedGraph g d 0 S.card Sᶜ.card L.numEdges :=
    { genus := fun u => ⟨L.genus (numbering S u), Nat.lt_succ_of_le (hle _)⟩
      ends := ends
      degree := fun i => ⟨L.degree i, Nat.lt_succ_of_le (hle' _)⟩
      leg := Fin.elim0
      connected :=
        { preconnected := fun u w => by simpa using hcon (numbering S u) (numbering S w)
          nonempty := ⟨Sum.inl (ends ⟨0, L.numEdges_pos⟩).1⟩ }
      degree_pos := L.degree_pos
      degree_sum := hdeg
      genus_eq := by
        have h3 := (numbering S).sum_comp L.genus
        have h4 : (∑ v, L.genus v) + L.numEdges + 1 - L.numVertices = g := hg
        have h5 := card_add_card_compl S
        rw [Fintype.card_fin] at h5
        dsimp only
        omega }
  refine ⟨S, Γ, o, ?_⟩
  change _ = LocalizationGraph.mk L.numVertices L.numEdges L.place L.genus L.endVertex L.endAxis
    L.degree L.degree_pos L.adjacent L.connected L.exists_edge L.numEdges_pos
  simp only [toricGraph, LocalizationGraph.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun v => (hpl v).symm, funext fun v => by simp [Γ], funext fun i => funext fun β =>
    ?_, funext fun i => funext fun β => ((exists_direction L i).2 β).symm, rfl⟩
  obtain rfl | rfl : β = o i ∨ β = !o i := by cases β <;> cases o i <;> simp
  · rw [Bool.xor_self]
    exact he0 i
  · rw [Bool.not_xor_self]
    exact he1 i

/-! ### The sum over the graphs -/

/-- A graph of positive degree has an edge. -/
theorem edges_pos (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) : 0 < e := by
  rcases e.eq_zero_or_pos with rfl | h
  · exact absurd Γ.degree_sum (by simpa using hd.ne)
  · exact h

/-- The data of a localisation graph of genus `g` and degree `d`: the numbers of its edges and
vertices, the numbers of the vertices at `p₀`, a bipartite graph and the directions of its edges. -/
abbrev Datum (g d : ℕ) : Type :=
  Σ (E : Fin (d + 1)) (V : Fin (E + 2)) (S : Finset (Fin V)),
    FixedGraph g d 0 S.card Sᶜ.card E × (Fin E → Bool)

/-- The localisation graph of its data. -/
def datumGraph (hd : 0 < d) (t : Datum g d) :
    {Γ : resolvedConifold.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d} :=
  ⟨toricGraph (numbering t.2.2.1) t.2.2.2.1 (edges_pos hd t.2.2.2.1) t.2.2.2.2,
    totalGenus_and_curveClass_toricGraph _ _ _ _⟩

/-- **Every localisation graph is given by unique data.** -/
theorem datumGraph_bijective (hd : 0 < d) : Function.Bijective (datumGraph (g := g) hd) := by
  constructor
  · rintro ⟨⟨E, hE⟩, ⟨V, hV⟩, S, Γ, o⟩ ⟨⟨E', hE'⟩, ⟨V', hV'⟩, S', Γ', o'⟩ h
    obtain rfl : E = E' := congrArg (fun L => L.1.numEdges) h
    obtain rfl : V = V' := congrArg (fun L => L.1.numVertices) h
    have := toricGraph_injective (congrArg Subtype.val h)
    dsimp only at this
    rw [this]
  · rintro ⟨L, hg, hc⟩
    obtain ⟨S, Γ, o, h⟩ := exists_toricGraph_eq L hg hc
    have h1 := StatementNotions.GromovWitten.sum_degree_eq hc
    have h2 : L.numEdges ≤ ∑ e, L.degree e := by
      simpa using card_nsmul_le_sum univ L.degree 1 fun e _ => L.degree_pos e
    have h3 := StatementNotions.GromovWitten.numVertices_le_numEdges_add_one L
    exact ⟨⟨⟨L.numEdges, by omega⟩, ⟨L.numVertices, by dsimp only; omega⟩, S, Γ, o⟩,
      Subtype.ext h⟩

/-- **The sum over the data** over the numbers of numberings is the sum over the bipartite
graphs. -/
theorem sum_datum (hd : 0 < d) (f : ∀ {a b e : ℕ}, FixedGraph g d 0 a b e → K) :
    ∑ t : Datum g d, f t.2.2.2.1 /
        ((Nat.factorial t.2.1 * Nat.factorial t.1 * 2 ^ (t.1 : ℕ) : ℕ) : K) =
      sumFixedGraph g d 0 f := by
  have : CharZero K := algebraRat.charZero K
  let F (a b e : ℕ) : K := ∑ Γ : FixedGraph g d 0 a b e, f Γ
  have h1 : ∀ (E V : ℕ) (S : Finset (Fin V)),
      ∑ x : FixedGraph g d 0 S.card Sᶜ.card E × (Fin E → Bool),
        f x.1 / ((V.factorial * E.factorial * 2 ^ E : ℕ) : K) =
      F S.card (V - S.card) E / ((V.factorial * E.factorial : ℕ) : K) := fun E V S => by
    rw [show V - S.card = Sᶜ.card by rw [card_compl, Fintype.card_fin], Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_div, F]
    push_cast
    field_simp
  have h2 : ∀ V E : ℕ, ∑ S : Finset (Fin V),
      F S.card (V - S.card) E / ((V.factorial * E.factorial : ℕ) : K) =
        ∑ a ∈ range (V + 1), F a (V - a) E /
          ((a.factorial * (V - a).factorial * E.factorial : ℕ) : K) := fun V E => by
    rw [← powerset_univ, sum_powerset_apply_card fun a => F a (V - a) E /
      ((V.factorial * E.factorial : ℕ) : K), card_univ, Fintype.card_fin]
    refine sum_congr rfl fun a ha => ?_
    have ha := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have : ((V.choose a : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
    rw [← Nat.choose_mul_factorial_mul_factorial ha, nsmul_eq_mul]
    push_cast
    field_simp
  simp only [Fintype.sum_sigma, h1, h2]
  rw [sumFixedGraph, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun E _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun V => ∑ a ∈ range (V + 1), F a (V - a) E /
      ((a.factorial * (V - a).factorial * (E : ℕ).factorial : ℕ) : K)),
    sum_range_diag_flip _ fun a b => F a b E /
      ((a.factorial * b.factorial * (E : ℕ).factorial : ℕ) : K)]
  refine sum_congr rfl fun a _ => sum_subset (range_mono (Nat.sub_le _ _)) fun b _ hb => ?_
  -- a connected graph has at most one vertex more than it has edges
  rw [show F a b E = 0 from sum_eq_zero fun Γ _ => absurd
    (StatementNotions.GromovWitten.numVertices_le_numEdges_add_one
      (toricGraph finSumFinEquiv Γ (edges_pos hd Γ) fun _ => false))
    (by rw [mem_range] at hb; dsimp only; omega), zero_div]

/-- **The sum over the localisation graphs** is the sum over the bipartite graphs. -/
theorem finsum_localizationGraph (hd : 0 < d) (f : ∀ {a b e : ℕ}, FixedGraph g d 0 a b e → K)
    {F : resolvedConifold.LocalizationGraph → K}
    (h : ∀ {a b e V : ℕ} (φ : Fin a ⊕ Fin b ≃ Fin V) (Γ : FixedGraph g d 0 a b e) (he : 0 < e)
      (o : Fin e → Bool), F (toricGraph φ Γ he o) =
        f Γ / ((V.factorial * e.factorial * 2 ^ e : ℕ) : K)) :
    ∑ᶠ L : {L : resolvedConifold.LocalizationGraph //
      L.totalGenus = g ∧ L.curveClass = conifoldClass d}, F L = sumFixedGraph g d 0 f := by
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (datumGraph_bijective hd)),
    finsum_eq_sum_of_fintype, ← sum_datum hd]
  exact sum_congr rfl fun t _ => h _ _ _ _

/-- The sums over the bipartite graphs are the values of the equivariant descendant invariants of the
resolved conifold at the weights of the circle. -/
theorem hasValue_closedGraphSum (hP : 0 < P) (hQ : 0 < Q) (hv : v ≠ 0) (g d : ℕ)
    {γ : List (ℕ × (Fin 2 → K))}
    {δ : Fin γ.length → Fin resolvedConifold.numTriangles → EquivariantField}
    (hδ : ∀ i α, HasValue (circlePoint P Q v) (δ i (triangle α)) ((γ.get i).2 α)) :
    HasValue (circlePoint P Q v)
      (resolvedConifold.descendantInvariant g (conifoldClass d) (fun i => (γ.get i).1) δ)
      (closedGraphSum P Q g d v γ) := by
  have h0 : conifoldClass 0 = 0 := zero_nsmul _
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [descendantInvariant_eq, if_pos h0, closedGraphSum_degree_zero]
    refine .sum fun α _ => ?_
    have h1 : (γ.map fun x => x.2 α).prod = ∏ i, (γ.get i).2 α := by
      rw [← Fin.prod_univ_fun_getElem]
      rfl
    have h2 : (univ.val.map fun i => (γ.get i).1) = (γ.map Prod.fst : List ℕ) := by
      rw [Fin.univ_val_map]
      exact congrArg _ (List.ext_get (by simp) fun i _ _ => by simp)
    have h3 : (∏ i, weightsAt P Q v α i)⁻¹ * hodgeIntegral g (γ.map Prod.fst : List ℕ)
        (∏ i, dualHodgePolynomial g (weightsAt P Q v α i)) = markedVertexContribution g
          (fun i => weightsAt P Q v α (axis α i)) ![] (γ.map Prod.fst : List ℕ) := by
      rw [markedVertexContribution_comp_perm, markedVertexContribution_no_flag]
    rw [h3, h1, h2]
    refine (congrArg (HasValue _ _) (mul_comm _ _)).mpr ?_
    exact .mul (.prod fun i _ => hδ i α) (.markedVertexContribution g
      (fun i => hasValue_tangentWeight P Q v α i) (fun i => weightsAt_ne_zero hP hQ hv α _)
      (fun j => j.elim0) (fun j => j.elim0) (fun _ h => absurd h (by decide)) _)
  · rw [descendantInvariant_eq, if_neg fun h => hd.ne' (GopakumarVafa.conifoldClass_injective
      (h.trans h0.symm)), ← finsum_comp_equiv (Equiv.ofBijective _ (datumGraph_bijective hd)),
      finsum_eq_sum_of_fintype, closedGraphSum, ← sum_datum hd]
    exact .sum fun t _ => hasValue_markedTerm _ _ _ _ hP hQ hv _ hδ

/-- **The closed invariants of the circle are the values of the equivariant descendant invariants**
of the resolved conifold at the weights of the circle. -/
theorem hasValue_descendantInvariant (hP : 0 < P) (hQ : 0 < Q) {v : ℂ} (hv : v ≠ 0) (g d : ℕ)
    {γ : List (ℕ × (Fin 2 → ℂ))}
    {δ : Fin γ.length → Fin resolvedConifold.numTriangles → EquivariantField}
    (hδ : ∀ i α, HasValue (circlePoint P Q v) (δ i (triangle α)) ((γ.get i).2 α)) :
    HasValue (circlePoint P Q v)
      (resolvedConifold.descendantInvariant g (conifoldClass d) (fun i => (γ.get i).1) δ)
      (fixedPointInvariant P Q g d v γ) := by
  rw [fixedPointInvariant_eq (Nat.add_pos_left hP Q) hv]
  exact hasValue_closedGraphSum hP hQ hv g d hδ

end FurtherNotions.TorusKnotBrane
