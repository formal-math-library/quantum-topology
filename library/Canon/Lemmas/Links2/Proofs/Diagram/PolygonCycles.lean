/-
Diagrams of polygons given by a successor on their vertices, and diagrams of vertex lists.
-/
import Canon.Lemmas.Diagram.PolygonUnique
import Canon.Lemmas.Diagram.Realization.Cycles

/-!
# Diagrams of polygons given by a successor on their vertices

Constructions of polygonal links give the vertices of the polygons as a finite type with a
successor, and say by `Diagram.PD.IsDiagramOfCycles` that a code is the diagram of these polygons.
Officially the polygons are given by vertex lists, and the condition is
`Diagram.PD.IsDiagramOfPolygons`.  A listing of the cycles of the successor turns one form into the
other.

The first condition also asks that every edge passes through at most one crossing, and does not
mention the components without crossings.

## Main results

* `exists_isDiagramOfCycles_iff`: for a finite type of vertices the first condition, with the right
  number of components without crossings, is the second one for the links no edge of which carries
  two double points of the projection.
* `exists_isDiagramOfCycles_addRight_iff`: the same, starting from vertex lists.
-/

open Set Diagram

namespace Published2.Links.PolygonCycles

variable {W : Type*} {D : PD} {k : ℕ} {m : Fin k → ℕ}

/-- The points of the polygons with vertex lists `v` that have the same shadow as another point, as
places on the edges. -/
def doublePoints (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    Set ((Σ j : Fin k, Fin (m j + 1)) × ℝ) :=
  {p | p ∈ univ ×ˢ Ico (0 : ℝ) 1 ∧ ∃ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q ∧
    polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q)}

/-- The next passage met upwards on a listed polygon is the passage of the next edge that carries
one. -/
theorem exists_pow_of_isNextOnCircle {σ : Equiv.Perm W} {φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W}
    (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩))
    {S : Set ((Σ j : Fin k, Fin (m j + 1)) × ℝ)} (hS : ∀ p ∈ S, p.2 ∈ Ioo (0 : ℝ) 1)
    (hinj : InjOn Prod.fst S) {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : q.1.1 = p.1.1)
    (h : IsNextOnCircle (polygonPlace '' {r | r ∈ S ∧ r.1.1 = p.1.1}) (m p.1.1 + 1) 1
      (polygonPlace p) (polygonPlace q)) :
    ∃ r : ℕ, 0 < r ∧ (σ ^ r) (φ p.1) = φ q.1 ∧
      ∀ n, 0 < n → n < r → ∀ t ∈ S, φ t.1 ≠ (σ ^ n) (φ p.1) := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain ⟨⟨j', i'⟩, s'⟩ := q
  obtain rfl : j' = j := hpq
  obtain ⟨z, h1, h2⟩ := h
  have hs : s ∈ Ioo (0 : ℝ) 1 := hS _ hp
  have hs' : s' ∈ Ioo (0 : ℝ) 1 := hS _ hq
  simp only [polygonPlace] at h1 h2
  push_cast at h1
  -- the number of edges from one place to the other
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = i' + z * (m j' + 1) - i := by
    refine Int.eq_ofNat_of_zero_le ?_ |>.imp fun _ h => h.symm
    have h3 : (-1 : ℝ) < ((i' + z * (m j' + 1) - i : ℤ) : ℝ) := by
      push_cast
      linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h4 : (-1 : ℤ) < i' + z * (m j' + 1) - i := by exact_mod_cast h3
    omega
  have hrR : (r : ℝ) = (i' : ℕ) + z * ((m j' : ℝ) + 1) - (i : ℕ) := by exact_mod_cast hr
  have hmod : ∀ n : ℕ, (σ ^ n) (φ ⟨j', i⟩) =
      φ ⟨j', ⟨(i + n) % (m j' + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ :=
    fun n => pow_apply_listing φ hφ j' i n
  have hend : (i + r) % (m j' + 1) = i' := by
    have h3 : ((i + r : ℕ) : ℤ) = i' + (m j' + 1 : ℕ) * z := by
      push_cast
      rw [hr]
      ring
    have h4 : (((i + r) % (m j' + 1) : ℕ) : ℤ) = i' := by
      rw [Int.natCast_mod, h3, Int.add_mul_emod_self_left, ← Int.natCast_mod,
        Nat.mod_eq_of_lt i'.2]
    exact_mod_cast h4
  have hr0 : 0 < r := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    subst h0
    have hii : i = i' := Fin.ext ((Nat.mod_eq_of_lt i.2).symm.trans hend)
    subst hii
    have hss : ((⟨j', i⟩, s) : (Σ j : Fin k, Fin (m j + 1)) × ℝ) = (⟨j', i⟩, s') :=
      hinj hp hq rfl
    have hss' : s = s' := congrArg Prod.snd hss
    subst hss'
    push_cast at hrR
    linarith
  refine ⟨r, hr0, ?_, fun n hn hnr t ht hte => ?_⟩
  · rw [hmod]
    exact congrArg φ (Sigma.ext rfl (heq_of_eq (Fin.ext hend)))
  · rw [hmod] at hte
    obtain ⟨⟨j'', i''⟩, s''⟩ := t
    have hte' := φ.injective hte
    obtain ⟨rfl, hi''⟩ := Sigma.mk.inj_iff.1 hte'
    have hi : (i'' : ℕ) = (i + n) % (m j'' + 1) := congrArg Fin.val (eq_of_heq hi'')
    have hs'' : s'' ∈ Ioo (0 : ℝ) 1 := hS _ ht
    have hdiv : ((i'' : ℕ) : ℝ) + (((i + n) / (m j'' + 1) : ℕ) : ℝ) * ((m j'' : ℝ) + 1) =
        (i : ℕ) + n := by
      have := Nat.mod_add_div (i + n) (m j'' + 1)
      rw [← hi] at this
      have h3 : ((i'' : ℕ) : ℝ) + ((m j'' : ℝ) + 1) * (((i + n) / (m j'' + 1) : ℕ) : ℝ) =
        (i : ℕ) + n := by exact_mod_cast this
      linarith
    refine h2 _ ⟨_, ⟨ht, rfl⟩, rfl⟩ (((i + n) / (m j'' + 1) : ℕ) : ℤ) ⟨?_, ?_⟩
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [polygonPlace, Int.cast_natCast, Int.cast_one, one_mul]
      linarith [hs.1, hs.2, hs''.1, hs''.2]
    · have hn1 : (n : ℝ) + 1 ≤ r := by exact_mod_cast hnr
      simp only [polygonPlace, Int.cast_natCast, Int.cast_one, one_mul]
      linarith [hs'.1, hs'.2, hs''.1, hs''.2]

variable (D) in
/-- **For a finite type of vertices, the diagrams of polygons given by a successor are the diagrams
of vertex lists no edge of which carries two double points.**  Here `φ` lists the vertices of the
polygons, and the components without crossings are the polygons without a passage. -/
theorem exists_isDiagramOfCycles_iff [Finite W] {σ : Equiv.Perm W}
    (P : W → EuclideanSpace ℝ (Fin 3)) (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W)
    (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩)) :
    (∃ (a b : D.Crossing → W × ℝ) (out : D.Dart → Bool), D.IsDiagramOfCycles σ P a b out ∧
      D.loops = (Finset.univ.filter fun j : Fin k =>
        ∀ c, (φ.symm (a c).1).1 ≠ j ∧ (φ.symm (b c).1).1 ≠ j).card) ↔
      D.IsDiagramOfPolygons (cycleVertices P φ) ∧
        InjOn Prod.fst (doublePoints (cycleVertices P φ)) := by
  classical
  have hpt := polygonPoint_cycleVertices (P := P) φ hφ
  constructor
  · rintro ⟨a, b, out, h, hloops⟩
    have hsc := sameCycle_iff_listing φ hφ
    set J := Finset.univ.filter fun j : Fin k =>
      ∀ c, (φ.symm (a c).1).1 ≠ j ∧ (φ.symm (b c).1).1 ≠ j with hJ
    let g : Fin D.loops ≃ J := (J.equivFinOfCardEq hloops.symm).symm
    have hg : ∀ i, (φ.symm (φ ⟨(g i).1, 0⟩)).1 = (g i).1 := fun i => by
      rw [Equiv.symm_apply_apply]
    refine ⟨h.isDiagramOfPolygons_cycleVertices φ hφ (fun i => φ ⟨(g i).1, 0⟩)
      (fun i i' hii => ?_) (fun i c => ?_) fun w => ?_, ?_⟩
    · rw [hsc, hg, hg] at hii
      exact g.injective (Subtype.ext hii)
    · have hi := (Finset.mem_filter.1 (g i).2).2 c
      rw [hsc, hsc, hg]
      exact ⟨fun e => hi.1 e.symm, fun e => hi.2 e.symm⟩
    · by_cases hw : (φ.symm w).1 ∈ J
      · refine Or.inl ⟨g.symm ⟨_, hw⟩, ?_⟩
        rw [hsc, hg, Equiv.apply_symm_apply]
      · rw [hJ, Finset.mem_filter, not_and, not_forall] at hw
        obtain ⟨c, hc⟩ := hw (Finset.mem_univ _)
        refine Or.inr ⟨c, ?_⟩
        rw [hsc, hsc]
        by_contra! hcon
        exact hc hcon
    · have key : ∀ p ∈ doublePoints (cycleVertices P φ), ∃ x : D.Crossing ⊕ D.Crossing,
          (φ p.1, p.2) = Sum.elim a b x := by
        rintro p ⟨hp, q, hq, hne, hsh⟩
        rw [hpt, hpt] at hsh
        obtain ⟨c, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h.eq_passage (φ p.1, p.2) ⟨mem_univ _, hp.2⟩
          (φ q.1, q.2) ⟨mem_univ _, hq.2⟩ (fun e => hne (Prod.ext (φ.injective
            (Prod.mk.inj e).1) (Prod.mk.inj e).2)) hsh
        exacts [⟨Sum.inl c, h1⟩, ⟨Sum.inr c, h1⟩]
      intro p hp q hq hpq
      obtain ⟨x, hx⟩ := key p hp
      obtain ⟨y, hy⟩ := key q hq
      have hxy : x = y := h.edge_injective (by
        have h1 : ∀ x, Sum.elim (fun c => (a c).1) (fun c => (b c).1) x = (Sum.elim a b x).1 := by
          rintro (c | c) <;> rfl
        rw [h1, h1, ← hx, ← hy]
        exact congrArg φ hpq)
      subst hxy
      exact Prod.ext hpq (Prod.mk.inj (hx.trans hy.symm)).2
  · rintro ⟨⟨hinj, a, b, ε, hab, hc, hdouble, hedge, hloops⟩, hone⟩
    set v := cycleVertices P φ
    have hcyc : ∀ w s, cyclePoint σ P (w, s) = polygonPoint v (φ.symm w, s) := fun w s => by
      rw [hpt, Equiv.apply_symm_apply]
    have hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0 := fun c => (hc c).2.2.2.1
    -- the passages are double points, at most one on each edge
    have hmem : ∀ x, Sum.elim a b x ∈ doublePoints v := by
      have hico : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → s ∈ Ico (0 : ℝ) 1 := fun h => ⟨h.1.le, h.2⟩
      rintro (c | c)
      · exact ⟨⟨mem_univ _, hico (hc c).1⟩, b c, ⟨mem_univ _, hico (hc c).2.1⟩,
          fun e => Sum.inl_ne_inr (hab (a₁ := Sum.inl c) (a₂ := Sum.inr c) e), (hc c).2.2.1⟩
      · exact ⟨⟨mem_univ _, hico (hc c).2.1⟩, a c, ⟨mem_univ _, hico (hc c).1⟩,
          fun e => Sum.inr_ne_inl (hab (a₁ := Sum.inr c) (a₂ := Sum.inl c) e), (hc c).2.2.1.symm⟩
    let a' : D.Crossing → W × ℝ := fun c => (φ (a c).1, (a c).2)
    let b' : D.Crossing → W × ℝ := fun c => (φ (b c).1, (b c).2)
    have hpass : ∀ d, cyclePassage a' b' d = (φ (dartPassage a b d).1, (dartPassage a b d).2) :=
      fun d => by
        unfold cyclePassage dartPassage
        split_ifs <;> rfl
    have hdir := dartDirection_eq_one_or (ε := ε) hturn
    let out : D.Dart → Bool := fun d => decide (dartDirection v a b ε d = 1)
    have hout : ∀ {d e}, dartDirection v a b ε e = -dartDirection v a b ε d → out e = !out d := by
      intro d e h
      rcases hdir d with h' | h' <;> simp [out, h, h']
    have hpassmem : ∀ d, dartPassage a b d ∈ range (Sum.elim a b) := fun d => by
      rcases dartPassage_eq_or a b d with h | h <;> rw [h]
      exacts [⟨Sum.inl _, rfl⟩, ⟨Sum.inr _, rfl⟩]
    refine ⟨a', b', out, ?_, ?_⟩
    · refine
        { injOn := fun p hp q hq hpq => ?_
          edge_injective := fun x y hxy => ?_
          mem_a := fun c => (hc c).1
          mem_b := fun c => (hc c).2.1
          shadow_eq := fun c => ?_
          turn_pos := fun c => ?_
          over_iff := fun c => ?_
          eq_passage := fun p hp q hq hne hsh => ?_
          out_edge := fun d => hout (hedge d).2.1
          out_opp := fun d => hout (dartDirection_add_two v a b ε d.1 d.2)
          next := fun d hd => ?_ }
      · rw [hcyc p.1 p.2, hcyc q.1 q.2] at hpq
        have h := hinj (x₁ := (φ.symm p.1, p.2)) ⟨mem_univ _, hp.2⟩ (x₂ := (φ.symm q.1, q.2))
          ⟨mem_univ _, hq.2⟩ hpq
        exact Prod.ext (φ.symm.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
      · refine hab (hone (hmem x) (hmem y) (φ.injective ?_))
        have h1 : ∀ x, Sum.elim (fun c => (a' c).1) (fun c => (b' c).1) x =
            φ (Sum.elim a b x).1 := by
          rintro (c | c) <;> rfl
        rw [← h1, ← h1]
        exact hxy
      · rw [← hpt, ← hpt]
        exact (hc c).2.2.1
      · have h := dartDirection_mul_turn_pos (ε := ε) hturn c 0
        rw [zero_add, dartPassage_zero, dartPassage_one, polygonTurn_cycleVertices φ hφ] at h
        refine h.trans_eq (congrArg (· * _) ?_)
        rcases hdir (c, 0) with h0 | h0 <;> rcases hdir (c, 1) with h1 | h1 <;>
          simp [out, h0, h1]
      · rw [← hpt, ← hpt]
        exact (hc c).2.2.2.2
      · rw [hcyc p.1 p.2, hcyc q.1 q.2] at hsh
        have hback : ∀ {p : W × ℝ} {q : (Σ j : Fin k, Fin (m j + 1)) × ℝ},
            (φ.symm p.1, p.2) = q → p = (φ q.1, q.2) := by
          rintro p _ rfl
          simp
        obtain ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hdouble (φ.symm p.1, p.2) ⟨mem_univ _, hp.2⟩
          (φ.symm q.1, q.2) ⟨mem_univ _, hq.2⟩ (fun e => hne (Prod.ext (φ.symm.injective
            (Prod.mk.inj e).1) (Prod.mk.inj e).2)) hsh
        exacts [⟨c, Or.inl ⟨hback h1, hback h2⟩⟩, ⟨c, Or.inr ⟨hback h1, hback h2⟩⟩]
      · have hd1 : dartDirection v a b ε d = 1 := of_decide_eq_true hd
        obtain ⟨h1, -, h3⟩ := hedge d
        rw [hd1] at h3
        have hset : {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1} =
            {r | r ∈ range (Sum.elim a b) ∧ r.1.1 = (dartPassage a b d).1.1} := by
          ext p
          simp only [mem_ofPred_eq, mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, exists_or,
            eq_comm]
        rw [hset] at h3
        obtain ⟨r, hr, hσ, hfree⟩ := exists_pow_of_isNextOnCircle hφ
          (S := range (Sum.elim a b)) (by
            rintro _ ⟨c | c, rfl⟩
            exacts [(hc c).1, (hc c).2.1])
          (by
            rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
            exact hone (hmem x) (hmem y) h)
          (hpassmem d) (hpassmem (D.edge d)) h1 h3
        refine ⟨r, hr, by rw [hpass, hpass]; exact hσ, fun q hq hqr d' => ?_⟩
        rw [hpass, hpass]
        exact hfree q hq hqr _ (hpassmem d')
    · rw [hloops]
      simp [a', b']

variable (D) in
/-- **The diagrams of vertex lists no edge of which carries two double points are the diagrams of
polygons given by a successor**, the successor of a vertex being the next one in its list. -/
theorem exists_isDiagramOfCycles_addRight_iff
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    (∃ (a b : D.Crossing → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (out : D.Dart → Bool),
      D.IsDiagramOfCycles (Equiv.sigmaCongrRight fun j => Equiv.addRight (1 : Fin (m j + 1)))
        (fun x => v x.1 x.2) a b out ∧
      D.loops = (Finset.univ.filter fun j : Fin k =>
        ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card) ↔
      D.IsDiagramOfPolygons v ∧ InjOn Prod.fst (doublePoints v) :=
  exists_isDiagramOfCycles_iff D (fun x => v x.1 x.2) (Equiv.refl _) fun _ _ => rfl

end Published2.Links.PolygonCycles
