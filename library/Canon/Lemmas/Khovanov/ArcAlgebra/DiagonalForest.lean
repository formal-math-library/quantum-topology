/-
Cohomology of a tree-like union of diagonals.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.DiagonalUnion

/-!
# Forests of diagonals

Fix an invariant set `X` of configurations of points `α` with coordinates `K`, closed under
reindexing of the points, and let `T r` be the configurations constant on the classes of a
setoid `r`.  A list `L` of pairs of points gives the union `F` of the diagonals `x i = x j` inside
`T r`.  If the class of the second point of every pair avoids the later pairs, every class of `F`
comes from `T r`, and a class of `F` that vanishes on every single diagonal is zero.

## Main definitions

* `DiagonalCollapse.constantOn X r`: the configurations constant on the classes of `r`.
* `DiagonalCollapse.pairUnion X r L`: the union of the diagonals of the pairs in `L`.
* `DiagonalCollapse.identify r e`: the setoid with the classes of the pair `e` joined.

## Main results

* `DiagonalCollapse.restrict_pairUnion`.
-/

universe w

open AlgebraicTopology

noncomputable section

namespace DiagonalCollapse

variable {α K : Type} [Fintype α] [Fintype K] {X : Set (α × K → ℝ)} {R : Type w} [CommRing R]

/-- The configurations constant on the classes of a setoid. -/
def constantOn (X : Set (α × K → ℝ)) (r : Setoid α) : Set (α × K → ℝ) :=
  {x | x ∈ X ∧ ∀ p q, r p q → ∀ k, x (p, k) = x (q, k)}

/-- The configurations in `constantOn X r` on the diagonal of one of the pairs. -/
def pairUnion (X : Set (α × K → ℝ)) (r : Setoid α) (L : List (α × α)) : Set (α × K → ℝ) :=
  {x | x ∈ constantOn X r ∧ ∃ e ∈ L, ∀ k, x (e.1, k) = x (e.2, k)}

open scoped Classical in
/-- The map of points that sends the class of the second point of a pair to the first point. -/
def identifyMap (r : Setoid α) (e : α × α) (p : α) : α :=
  if r e.2 p then e.1 else p

/-- The setoid with the classes of a pair joined. -/
def identify (r : Setoid α) (e : α × α) : Setoid α :=
  r.comap (identifyMap r e)

omit [Fintype α] in
/-- Joining two classes makes the setoid coarser. -/
theorem le_identify (r : Setoid α) (e : α × α) : r ≤ identify r e := by
  intro p q h
  show r (identifyMap r e p) (identifyMap r e q)
  unfold identifyMap
  by_cases hp : r e.2 p
  · rw [if_pos hp, if_pos (r.trans' hp h)]
  · rwa [if_neg hp, if_neg fun hq => hp (r.trans' hq (r.symm' h))]

omit [Fintype α] in
/-- The points of the pair are in one class of the joined setoid. -/
theorem identify_pair (r : Setoid α) (e : α × α) : identify r e e.1 e.2 := by
  show r (identifyMap r e e.1) (identifyMap r e e.2)
  unfold identifyMap
  rw [if_pos (r.refl' e.2), ite_self]

omit [Fintype α] [Fintype K] in
/-- A configuration constant on classes and equal at a pair is fixed by the identification map. -/
theorem apply_identifyMap {r : Setoid α} {e : α × α} {x : α × K → ℝ} (hx : x ∈ constantOn X r)
    (he : ∀ k, x (e.1, k) = x (e.2, k)) (p : α) (k : K) : x (identifyMap r e p, k) = x (p, k) := by
  unfold identifyMap
  by_cases hp : r e.2 p
  · rw [if_pos hp, he k, hx.2 _ _ hp k]
  · rw [if_neg hp]

omit [Fintype α] [Fintype K] in
/-- The joined setoid gives the diagonal of the pair. -/
theorem mem_constantOn_identify {r : Setoid α} {e : α × α} {x : α × K → ℝ} :
    x ∈ constantOn X (identify r e) ↔ x ∈ constantOn X r ∧ ∀ k, x (e.1, k) = x (e.2, k) := by
  constructor
  · exact fun hx => ⟨⟨hx.1, fun p q h => hx.2 p q (le_identify r e h)⟩,
      fun k => hx.2 _ _ (identify_pair r e) k⟩
  · rintro ⟨hx, he⟩
    refine ⟨hx.1, fun p q h k => ?_⟩
    rw [← apply_identifyMap hx he p k, ← apply_identifyMap hx he q k]
    exact hx.2 _ _ h k

omit [Fintype α] [Fintype K] in
/-- The configurations constant on classes are a union of diagonals. -/
theorem isDiagonalUnion_constantOn (X : Set (α × K → ℝ)) (r : Setoid α) :
    IsDiagonalUnion X (constantOn X r) :=
  ⟨Unit, fun _ => {pq | r pq.1.1 pq.2.1 ∧ pq.1.2 = pq.2.2}, Set.ext fun x =>
    ⟨fun hx => ⟨hx.1, (), fun pq hpq => by
        obtain ⟨⟨p, k⟩, q, l⟩ := pq
        change r p q ∧ k = l at hpq
        obtain ⟨h, rfl⟩ := hpq
        exact hx.2 p q h k⟩,
      fun hx => ⟨hx.1, fun p q h k => hx.2.elim fun _ hk => hk ((p, k), (q, k)) ⟨h, rfl⟩⟩⟩⟩

omit [Fintype α] [Fintype K] in
/-- The union over a list with a new head. -/
theorem pairUnion_cons (X : Set (α × K → ℝ)) (r : Setoid α) (e : α × α) (L : List (α × α)) :
    pairUnion X r (e :: L) = constantOn X (identify r e) ∪ pairUnion X r L := by
  ext x
  constructor
  · rintro ⟨hx, f, hf, he⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact Or.inl (mem_constantOn_identify.2 ⟨hx, he⟩)
    · exact Or.inr ⟨hx, f, hf, he⟩
  · rintro (hx | ⟨hx, f, hf, he⟩)
    · exact ⟨(mem_constantOn_identify.1 hx).1, e, List.mem_cons_self,
        (mem_constantOn_identify.1 hx).2⟩
    · exact ⟨hx, f, List.mem_cons_of_mem _ hf, he⟩

omit [Fintype α] [Fintype K] in
/-- The empty union. -/
theorem pairUnion_nil (X : Set (α × K → ℝ)) (r : Setoid α) : pairUnion X r [] = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hx => hx.2.elim fun _ h => List.not_mem_nil h.1

omit [Fintype α] [Fintype K] in
/-- The common part of the first diagonal and the others is the union for the joined setoid. -/
theorem constantOn_inter_pairUnion (X : Set (α × K → ℝ)) (r : Setoid α) (e : α × α)
    (L : List (α × α)) :
    constantOn X (identify r e) ∩ pairUnion X r L = pairUnion X (identify r e) L :=
  Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩,
    fun h => ⟨h.1, (mem_constantOn_identify.1 h.1).1, h.2⟩⟩

omit [Fintype α] [Fintype K] in
/-- A union of diagonals of pairs is a union of diagonals. -/
theorem isDiagonalUnion_pairUnion (X : Set (α × K → ℝ)) (r : Setoid α) (L : List (α × α)) :
    IsDiagonalUnion X (pairUnion X r L) := by
  induction L with
  | nil =>
    rw [pairUnion_nil]
    exact IsDiagonalUnion.empty
  | cons e L ih =>
    rw [pairUnion_cons]
    exact (isDiagonalUnion_constantOn X _).union ih

/-- A list of pairs is leafy for `r` when the class of the second point of each pair contains no
point of a later pair. -/
def IsLeafy (r : Setoid α) (L : List (α × α)) : Prop :=
  L.Pairwise fun e f => ¬r e.2 f.1 ∧ ¬r e.2 f.2

omit [Fintype α] in
/-- Joining the classes of the head keeps the tail leafy. -/
theorem IsLeafy.tail {r : Setoid α} {e : α × α} {L : List (α × α)} (h : IsLeafy r (e :: L)) :
    IsLeafy (identify r e) L := by
  obtain ⟨he, hL⟩ := List.pairwise_cons.1 h
  refine hL.imp_of_mem fun {f g} hf hg hfg => ?_
  have hfix : ∀ {p : α}, ¬r e.2 p → identifyMap r e p = p := fun hp => if_neg hp
  constructor <;> intro hr <;> change r (identifyMap r e f.2) (identifyMap r e _) at hr
  · rw [hfix (he f hf).2, hfix (he g hg).1] at hr
    exact hfg.1 hr
  · rw [hfix (he f hf).2, hfix (he g hg).2] at hr
    exact hfg.2 hr

omit [Fintype α] [Fintype K] in
/-- Every class of a space without configurations is zero. -/
theorem eq_zero_of_eq_empty {U : Set (α × K → ℝ)} (hU : U = ∅) {k : ℕ}
    (γ : singularCohomologyB R U R k) : γ = 0 := by
  have : IsEmpty U := Set.isEmpty_coe_sort.2 hU
  obtain ⟨c, rfl⟩ := singularCohomologyB.exists_mk_eq γ
  refine singularCohomologyB.mk_eq_zero_iff.2 ?_
  have hc : (c : singularCochain U R k) = 0 :=
    funext fun σ => (IsEmpty.false (SingularSimplex.toMap σ (Classical.arbitrary _))).elim
  rw [hc]
  exact zero_mem _

omit [Fintype α] [Fintype K] in
/-- Restrictions along equal sets. -/
theorem map_inclusionMap_map {U V W : Set (α × K → ℝ)} (h : U ⊆ V) (h' : V ⊆ W) (k : ℕ)
    (γ : singularCohomologyB R W R k) :
    singularCohomologyB.map R R k (inclusionMap h) (singularCohomologyB.map R R k
      (inclusionMap h') γ) = singularCohomologyB.map R R k (inclusionMap (h.trans h')) γ :=
  singularCohomologyB.map_map k _ _ γ

/-- Every class of a leafy union of diagonals comes from the configurations constant on classes,
and a class of the union that vanishes on every diagonal is zero. -/
theorem restrict_pairUnion (hX : Invariant X)
    (hre : ∀ x ∈ X, ∀ φ : α → α, (fun p => x (φ p.1, p.2)) ∈ X) :
    ∀ (L : List (α × α)) (r : Setoid α), IsLeafy r L →
      (∀ k, Function.Surjective (singularCohomologyB.map R R k
        (inclusionMap (fun _ hx => hx.1 : pairUnion X r L ⊆ constantOn X r)))) ∧
      ∀ (k : ℕ) (δ : singularCohomologyB R (pairUnion X r L) R k),
        (∀ e ∈ L, ∀ h : constantOn X (identify r e) ⊆ pairUnion X r L,
          singularCohomologyB.map R R k (inclusionMap h) δ = 0) → δ = 0
  | [], r, _ => ⟨fun k δ => ⟨0, (map_zero _).trans (eq_zero_of_eq_empty (pairUnion_nil X r) δ).symm⟩,
      fun k δ _ => eq_zero_of_eq_empty (pairUnion_nil X r) δ⟩
  | e :: L, r, hleaf => by
    obtain ⟨hsurj₁, hdet₁⟩ := restrict_pairUnion hX hre L r (List.pairwise_cons.1 hleaf).2
    obtain ⟨hsurj₂, hdet₂⟩ := restrict_pairUnion hX hre L (identify r e) hleaf.tail
    have hone : constantOn X (identify r e) ⊆ pairUnion X r (e :: L) :=
      (pairUnion_cons X r e L).symm ▸ Set.subset_union_left
    have hrest : pairUnion X r L ⊆ pairUnion X r (e :: L) :=
      (pairUnion_cons X r e L).symm ▸ Set.subset_union_right
    have hinj : ∀ (k : ℕ) (δ : singularCohomologyB R (pairUnion X r (e :: L)) R k),
        singularCohomologyB.map R R k (inclusionMap hone) δ = 0 →
          singularCohomologyB.map R R k (inclusionMap hrest) δ = 0 → δ = 0 := by
      revert hone hrest
      rw [pairUnion_cons]
      intro hone hrest k δ h₁ h₂
      refine (isDiagonalUnion_constantOn X (identify r e)).eq_zero_of_restrict
        (isDiagonalUnion_pairUnion X r L) hX (fun j => ?_) δ h₁ h₂
      have hsub : ∀ (W : Set (α × K → ℝ)), W = pairUnion X (identify r e) L →
          ∀ h : W ⊆ constantOn X (identify r e),
            Function.Surjective (singularCohomologyB.map R R j (inclusionMap h)) := by
        rintro W rfl h
        exact hsurj₂ j
      exact hsub _ (constantOn_inter_pairUnion X r e L) _
    refine ⟨fun k δ => ?_, fun k δ hδ => hinj k δ (hδ e List.mem_cons_self hone)
      (hdet₁ k _ fun f hf h => ?_)⟩
    · let π : C(constantOn X r, constantOn X (identify r e)) :=
        ⟨fun x => ⟨fun p => x.1 (identifyMap r e p.1, p.2), hre _ x.2.1 _,
          fun p q h k => x.2.2 _ _ h k⟩, Continuous.subtype_mk
            (continuous_pi fun p => (continuous_apply (identifyMap r e p.1, p.2)).comp
              continuous_subtype_val) _⟩
      let s : C(constantOn X (identify r e), constantOn X r) :=
        inclusionMap fun x hx => (mem_constantOn_identify.1 hx).1
      let π' : C(pairUnion X r L, pairUnion X (identify r e) L) :=
        ⟨fun x => ⟨fun p => x.1 (identifyMap r e p.1, p.2), ⟨hre _ x.2.1.1 _,
          fun p q h k => x.2.1.2 _ _ h k⟩, x.2.2.imp fun f hf => ⟨hf.1, fun k => by
            have hf' := (List.pairwise_cons.1 hleaf).1 f hf.1
            show x.1 (identifyMap r e f.1, k) = x.1 (identifyMap r e f.2, k)
            unfold identifyMap
            rw [if_neg hf'.1, if_neg hf'.2]
            exact hf.2 k⟩⟩, Continuous.subtype_mk
              (continuous_pi fun p => (continuous_apply (identifyMap r e p.1, p.2)).comp
              continuous_subtype_val) _⟩
      obtain ⟨g₁, hg₁⟩ : ∃ g, singularCohomologyB.map R R k s g =
          singularCohomologyB.map R R k (inclusionMap hone) δ := by
        refine ⟨singularCohomologyB.map R R k π (singularCohomologyB.map R R k
          (inclusionMap hone) δ), ?_⟩
        have hπs : π.comp s = ContinuousMap.id _ := by
          ext x p
          exact apply_identifyMap (mem_constantOn_identify.1 x.2).1
            (mem_constantOn_identify.1 x.2).2 p.1 p.2
        rw [singularCohomologyB.map_map, hπs, singularCohomologyB.map_id]
        rfl
      have hrF : pairUnion X r (e :: L) ⊆ constantOn X r := fun _ hx => hx.1
      -- the difference vanishes on the first diagonal
      set δ' := δ - singularCohomologyB.map R R k (inclusionMap hrF) g₁ with hδ'
      have hfirst : singularCohomologyB.map R R k (inclusionMap hone) δ' = 0 := by
        rw [hδ', map_sub, map_inclusionMap_map, ← hg₁, sub_self]
      obtain ⟨h₀, hh₀⟩ := hsurj₁ k (singularCohomologyB.map R R k (inclusionMap hrest) δ')
      refine ⟨g₁ + (h₀ - singularCohomologyB.map R R k π
        (singularCohomologyB.map R R k s h₀)), sub_eq_zero.1 (hinj k _ ?_ ?_)⟩
      · have hdiag : singularCohomologyB.map R R k (inclusionMap (hone.trans hrF))
            (h₀ - singularCohomologyB.map R R k π (singularCohomologyB.map R R k s h₀)) = 0 := by
          have hs : inclusionMap (hone.trans hrF) = s := rfl
          have hπs : π.comp s = ContinuousMap.id _ := by
            ext x p
            exact apply_identifyMap (mem_constantOn_identify.1 x.2).1
              (mem_constantOn_identify.1 x.2).2 p.1 p.2
          rw [hs, map_sub, singularCohomologyB.map_map k π, hπs, singularCohomologyB.map_id,
            LinearMap.id_apply, sub_self]
        rw [map_sub, map_inclusionMap_map hone hrF, map_add, hdiag, add_zero, ← hg₁]
        exact sub_self _
      · have hzero : singularCohomologyB.map R R k (inclusionMap (hrest.trans hrF))
            (singularCohomologyB.map R R k π (singularCohomologyB.map R R k s h₀)) = 0 := by
          have hin : pairUnion X (identify r e) L ⊆ pairUnion X r L :=
            fun x hx => ⟨(mem_constantOn_identify.1 hx.1).1, hx.2⟩
          have hmid : pairUnion X (identify r e) L ⊆ constantOn X (identify r e) :=
            fun _ hx => hx.1
          have e₁ : (s.comp π).comp (inclusionMap (hrest.trans hrF)) =
              (inclusionMap (hin.trans fun _ hx => hx.1)).comp π' := rfl
          rw [singularCohomologyB.map_map, singularCohomologyB.map_map, ← ContinuousMap.comp_assoc,
            e₁, ← singularCohomologyB.map_map]
          have e₂ : singularCohomologyB.map R R k (inclusionMap (hin.trans fun _ hx => hx.1)) h₀ =
              singularCohomologyB.map R R k (inclusionMap hmid)
                (singularCohomologyB.map R R k (inclusionMap hone) δ') := by
            rw [← map_inclusionMap_map hin (fun _ hx => hx.1), hh₀, map_inclusionMap_map,
              map_inclusionMap_map]
          rw [e₂, hfirst, map_zero, map_zero]
        rw [map_sub, map_inclusionMap_map hrest hrF, map_add, map_sub, hzero, sub_zero, hh₀, hδ',
          map_sub, map_inclusionMap_map hrest hrF]
        abel
    · rw [map_inclusionMap_map]
      exact hδ f (List.mem_cons_of_mem _ hf) _

end DiagonalCollapse
