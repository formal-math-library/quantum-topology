/-
Plane graphs with a frontier are circular planar graphs.
-/
import Canon.Lemmas.Graph.PlaneFrontier
import Canon.Published3.Graph.CircularPlanar

/-!
# Plane graphs with a frontier

The proofs about planar graphs that are built layer by layer use `Graph.IsPlaneFrontier`: the graph
of an edge list, with one more vertex, the apex, joined to the entries of a list of vertices, has a
rotation of genus zero in which the edges leave the apex in the order of the list. A loop at the
apex marks where the list begins, and the map has spare edges. This file compares this notion with
the circular planar graphs `Published3.IsCircularPlanar`. Both are compared with a third form,
`HasApexMap`, on the darts of the edge list and of the edges to the apex alone.

## Main results

* `isCircularPlanar_iff_isPlaneFrontier`: the graph of an edge list is circular planar with the
  boundary vertices `f` if and only if `f` has no repeated entry and is a frontier of the graph.
-/

namespace Published3.Links.PlaneFrontier

open CombinatorialMapB Equiv Graph

/-- A map of genus zero and the vertices of its darts, carried to other darts. -/
theorem transport {D D' W : Type*} [Finite D] [Finite D'] {α : Perm D} {α' : Perm D'}
    (hα : (∀ d, α (α d) = d) ∧ ∀ d, α d ≠ d) (hα' : (∀ d, α' (α' d) = d) ∧ ∀ d, α' d ≠ d)
    (φ : D ≃ D') (hφ : ∀ d, φ (α d) = α' (φ d)) {σ : Perm D'} {base : D' → W}
    (h : IsGenusZero σ α') (hb : IsCycleLabelling σ base) :
    IsGenusZero (φ.symm.permCongr σ) α ∧
      IsCycleLabelling (φ.symm.permCongr σ) (base ∘ φ) := by
  have h1 : ∀ d, φ (φ.symm.permCongr σ d) = σ (φ d) := fun d => by simp [permCongr_apply]
  exact ⟨h.of_injective hα'.1 hα'.2 hα.1 hα.2 φ φ.injective h1 hφ,
    fun d => (congrArg base (h1 d)).trans (hb.1 _),
    fun d d' hdd => sameCycle_of_injective φ φ.injective h1 (hb.2 _ _ hdd)⟩

variable {n : ℕ} (es : List (Fin n × Fin n)) (f : List (Fin n))

/-- The vertex at a dart of the graph with the apex, which is `none`. The first darts of the edges
to the apex lie at the frontier. -/
def dartEnd : (Fin es.length ⊕ Fin f.length) × Bool → Option (Fin n)
  | (.inl i, b) => some (edgeListEnd es (i, b))
  | (.inr j, false) => some (f.get j)
  | (.inr _, true) => none

/-- The graph with the apex has a rotation of genus zero in which the edges leave the apex in the
order of the frontier. -/
def HasApexMap : Prop :=
  ∃ τ : Perm ((Fin es.length ⊕ Fin f.length) × Bool), IsGenusZero τ (edgeFlip _) ∧
    IsCycleLabelling τ (dartEnd es f) ∧ ∀ j, τ (.inr j, true) = (.inr (finRotate _ j), true)

/-- Circular planar graphs in terms of the darts of the edge list. -/
theorem isCircularPlanar_iff :
    IsCircularPlanar (Code.toGraph es) f.get ↔ f.Nodup ∧ HasApexMap es f := by
  set G := addApex (Code.toGraph es) f.get with hG
  have hE : ∀ x, x ∈ G.edgeSet := by
    rintro (i | j)
    exacts [.inl ⟨i, trivial, rfl⟩, .inr ⟨j, rfl⟩]
  have hflip : (∀ d, G.dartFlip (G.dartFlip d) = d) ∧ ∀ d, G.dartFlip d ≠ d :=
    ⟨edgeFlip_edgeFlip, edgeFlip_ne⟩
  let Φ (c : Fin es.length ⊕ Fin f.length → Bool) :
      (Fin es.length ⊕ Fin f.length) × Bool ≃ ↥G.edgeSet × Bool :=
    { toFun p := (⟨p.1, hE _⟩, p.2 ^^ c p.1)
      invFun p := (p.1.1, p.2 ^^ c p.1.1)
      left_inv p := by simp
      right_inv p := by simp }
  have hΦ : ∀ c d, Φ c (edgeFlip _ d) = G.dartFlip (Φ c d) := fun c d =>
    Prod.ext rfl (Bool.not_xor _ _)
  have heuler : ∀ σ : Perm (↥G.edgeSet × Bool), G.numDartOrbits {σ} +
      G.numDartOrbits {σ * G.dartFlip} = G.edgeSet.ncard + 2 * G.numDartOrbits {σ, G.dartFlip} ↔
      IsGenusZero σ G.dartFlip := fun σ => by
    rw [isGenusZero_iff_euler _ _ hflip.1 hflip.2]
    have h : numOrbits ({G.dartFlip} : Set (Perm (↥G.edgeSet × Bool))) = G.edgeSet.ncard :=
      (numOrbits_prodCongr_boolNot _).trans (Nat.card_coe_set_eq _)
    rw [h]
    rfl
  have hflip' : (∀ d, edgeFlip (Fin es.length ⊕ Fin f.length) (edgeFlip _ d) = d) ∧
      ∀ d, edgeFlip (Fin es.length ⊕ Fin f.length) d ≠ d := ⟨edgeFlip_edgeFlip, edgeFlip_ne⟩
  constructor
  · rintro ⟨hinj, -, -, -, base, σ, hrot, hapex, h⟩
    have hex : ∀ i, ∃ c : Bool, ∀ b,
        base (⟨.inl i, hE _⟩, b ^^ c) = some (edgeListEnd es (i, b)) := by
      intro i
      obtain ⟨x, y, hxy, hx, hy⟩ := hrot.1 ⟨.inl i, hE _⟩
      rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨false, by rintro (_ | _); exacts [hx, hy]⟩
      · exact ⟨true, by rintro (_ | _); exacts [hy, hx]⟩
    choose c hc using hex
    obtain ⟨h1, h2⟩ := transport hflip' hflip (Φ (Sum.elim c fun _ => true)) (hΦ _) ((heuler σ).1 h)
      hrot.2
    have hbase : base ∘ Φ (Sum.elim c fun _ => true) = dartEnd es f := by
      funext ⟨x, b⟩
      rcases x with i | j
      · exact hc i b
      · have hl : s(base (⟨.inr j, hE _⟩, false), base (⟨.inr j, hE _⟩, true)) =
          s(none, some (f.get j)) := hrot.1 ⟨.inr j, hE _⟩
        rw [(hapex j).1, Sym2.congr_right] at hl
        cases b
        exacts [hl, (hapex j).1]
    refine ⟨List.nodup_iff_injective_get.2 hinj, _, h1, hbase ▸ h2, fun j => ?_⟩
    rw [permCongr_apply]
    exact congrArg (Φ _).symm (hapex j).2
  · rintro ⟨hnd, τ, h1, h2, h3⟩
    let c : Fin es.length ⊕ Fin f.length → Bool := Sum.elim (fun _ => false) fun _ => true
    obtain ⟨h4, h5⟩ := transport hflip hflip' (Φ c).symm (fun d => by
      rw [symm_apply_eq, hΦ, apply_symm_apply]) h1 h2
    refine ⟨List.nodup_iff_injective_get.1 hnd, fun _ => trivial, Set.toFinite _, Set.toFinite _, _,
      _, ⟨?_, h5⟩, fun j => ⟨rfl, ?_⟩, (heuler _).2 h4⟩
    · rintro ⟨i | j, -⟩
      · exact ⟨_, _, rfl, rfl, rfl⟩
      · rfl
    · rw [permCongr_apply]
      exact congrArg (Φ c) (h3 j)

/-- A rotation in which the dart `a` is left out. -/
theorem skip_apply {D : Type*} [DecidableEq D] (σ : Perm D) {a d : D} (h : d ≠ a) :
    (σ * swap (σ⁻¹ a) a) d = if σ d = a then σ a else σ d := by
  split_ifs with h'
  · rw [← Perm.eq_inv_iff_eq.2 h', Perm.mul_swap_apply_left]
  · exact Perm.mul_swap_apply_of_ne_of_ne σ (fun h2 => h' (Perm.eq_inv_iff_eq.1 h2)) h

/-- The last element of a cycle, given as a list, is followed by the first. -/
theorem apply_last {D : Type*} {σ : Perm D} {a b : D} {l : List D}
    (h : (a :: l ++ [b]).IsChain fun d d' => σ d = d') (hnd : (a :: l ++ [b]).Nodup)
    (hb : σ b ∈ a :: l ++ [b]) : σ b = a := by
  obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hb
  cases i with
  | zero => exact hib.symm
  | succ i =>
    have h1 := List.isChain_iff_getElem.1 h i hi
    have h2 : (a :: l ++ [b])[i] = (a :: l ++ [b])[l.length + 1]'(by simp) :=
      σ.injective (by rw [h1, hib]; simp)
    rw [hnd.getElem_inj_iff] at h2
    simp at hi
    omega

/-- The rotation of `Fin m` in terms of numbers. -/
theorem val_finRotate {m : ℕ} (j : Fin m) :
    (finRotate m j).val = if j.val + 1 = m then 0 else j.val + 1 := by
  cases m with
  | zero => exact j.elim0
  | succ m => rw [coe_finRotate]; simp [Fin.ext_iff]

variable {es f}

/-- After the second dart of the loop comes the first. -/
theorem apply_root (M : PlaneFrontierMap es f) : M.σ (M.root, true) = (M.root, false) := by
  refine apply_last M.chain M.nodup_apexDarts ?_
  have h1 : M.base (M.σ (M.root, true)) = .inl none := (M.labelling.1 _).trans (M.base_root true)
  generalize M.σ (M.root, true) = d at h1
  obtain ⟨i, b⟩ := d
  rcases M.base_cases (i, b) with ⟨v, h2, -⟩ | ⟨-, h2 | ⟨h2, h3⟩⟩ | ⟨h2, -⟩
  · simp [h1] at h2
  · cases b <;> simp_all
  · simp_all
  · simp [h1] at h2

/-- After the first dart of the loop comes the first edge to the apex. -/
theorem apply_root_false (M : PlaneFrontierMap es f) (h : 0 < M.front.length) :
    M.σ (M.root, false) = (M.front[0], true) := by
  have := List.isChain_iff_getElem.1 M.chain 0 (by simp)
  simpa [h] using this

/-- After an edge to the apex comes the next one or the loop. -/
theorem apply_front (M : PlaneFrontierMap es f) {j : ℕ} (hj : j < M.front.length) :
    M.σ (M.front[j], true) =
      if h : j + 1 < M.front.length then (M.front[j + 1], true) else (M.root, true) := by
  have := List.isChain_iff_getElem.1 M.chain (j + 1) (by simp; omega)
  simpa [List.getElem_append, hj] using this

/-- The map of a plane graph with a frontier, without the loop and the spare edges. -/
theorem hasApexMap_of_isPlaneFrontier (h : IsPlaneFrontier es f) : HasApexMap es f := by
  obtain ⟨M, -⟩ := h 0
  let _ := M.fintype
  let _ := M.decEq
  have hr : M.real.length = es.length := by simpa using congrArg List.length M.base_real
  have hf : M.front.length = f.length := by simpa using congrArg List.length M.base_front
  let E : Fin es.length ⊕ Fin f.length → M.ι :=
    Sum.elim (fun i => M.real[i.1]'(by omega)) fun j => M.front[j.1]'(by omega)
  let emb : (Fin es.length ⊕ Fin f.length) × Bool → M.ι × Bool := fun p => (E p.1, p.2)
  obtain ⟨hnd₁, hnd₂⟩ := List.nodup_cons.1 M.nodup
  obtain ⟨hnd₃, hnd₄, hnd₅⟩ := List.nodup_append.1 hnd₂
  have hE : Function.Injective E := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (Fin.ext (hnd₃.getElem_inj_iff.1 h))
    · exact absurd h (hnd₅ _ (List.getElem_mem _) _ (List.getElem_mem _))
    · exact absurd h.symm (hnd₅ _ (List.getElem_mem _) _ (List.getElem_mem _))
    · exact congrArg _ (Fin.ext (hnd₄.getElem_inj_iff.1 h))
  have hroot : ∀ e, E e ≠ M.root := by
    rintro (i | i) h
    · exact hnd₁ (h ▸ List.mem_append_left _ (List.getElem_mem _))
    · exact hnd₁ (h ▸ List.mem_append_right _ (List.getElem_mem _))
  have hemb : Function.Injective emb := fun p q h =>
    Prod.ext (hE (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  let x : M.ι × Bool := (M.root, true)
  let y : M.ι × Bool := (M.root, false)
  let σ₁ := M.σ * swap (M.σ⁻¹ x) x
  let σ₂ := σ₁ * swap (σ₁⁻¹ y) y
  let base := Function.update (Function.update M.base x (.inr x)) y (.inr y)
  have hxy : x ≠ y := fun h => Bool.noConfusion (Prod.ext_iff.1 h).2
  have hgz : IsGenusZero σ₂ (edgeFlip M.ι) :=
    (M.genusZero.mul_swap_inv_self edgeFlip_edgeFlip x).mul_swap_inv_self edgeFlip_edgeFlip y
  have hlab : IsCycleLabelling σ₂ base := by
    refine (M.labelling.mul_swap_inv_update x (M.base_ne_inr (.inl rfl) true)).mul_swap_inv_update y
      fun d => ?_
    by_cases hd : d = x
    · rw [hd, Function.update_self]
      exact fun h => hxy (Sum.inr.inj h)
    · rw [Function.update_of_ne hd]
      exact M.base_ne_inr (.inl rfl) false d
  have hbase : ∀ p, base (emb p) = .inl (dartEnd es f p) := by
    rintro ⟨e, b⟩
    have h1 : ∀ b', emb (e, b) ≠ (M.root, b') := fun b' h => hroot e (Prod.ext_iff.1 h).1
    refine (Function.update_of_ne (h1 _) _ _).trans ((Function.update_of_ne (h1 _) _ _).trans ?_)
    rcases e with i | j
    · exact M.base_real_getElem i.1 i.2 _ b
    · cases b
      · have h2 := List.getElem_of_eq M.base_front (i := j.1) (by simp [hf])
        rwa [List.getElem_map, List.getElem_map] at h2
      · exact M.base_apex _ (List.getElem_mem _)
  have hclosed : ∀ p, ∃ q, emb q = σ₂ (emb p) := by
    intro p
    have h1 : base (σ₂ (emb p)) = .inl (dartEnd es f p) := (hlab.1 _).trans (hbase p)
    generalize σ₂ (emb p) = d at h1
    have hy : d ≠ y := fun h => by simp [base, h] at h1
    have hx : d ≠ x := fun h => by simp [base, h, Function.update_of_ne hxy] at h1
    have h2 : d.1 ≠ M.root := fun h => by
      obtain ⟨i, _ | _⟩ := d
      exacts [hy (Prod.ext h rfl), hx (Prod.ext h rfl)]
    have h3 : M.base d = .inl (dartEnd es f p) :=
      ((Function.update_of_ne hy _ _).trans (Function.update_of_ne hx _ _)).symm.trans h1
    have h4 : d.1 ∈ M.real ∨ d.1 ∈ M.front := by
      by_contra! h
      exact Sum.inr_ne_inl ((M.base_spare d.1 h2 h.1 h.2 d.2).symm.trans h3)
    rcases h4 with h4 | h4
    · obtain ⟨i, hi, h5⟩ := List.getElem_of_mem h4
      exact ⟨(.inl ⟨i, hr ▸ hi⟩, d.2), Prod.ext h5 rfl⟩
    · obtain ⟨i, hi, h5⟩ := List.getElem_of_mem h4
      exact ⟨(.inr ⟨i, hf ▸ hi⟩, d.2), Prod.ext h5 rfl⟩
  choose τ hτ using hclosed
  have hτi : Function.Injective τ := fun p q h => hemb (σ₂.injective (by rw [← hτ, ← hτ, h]))
  let τ' := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi)
  refine ⟨τ', hgz.of_injective edgeFlip_edgeFlip edgeFlip_ne edgeFlip_edgeFlip edgeFlip_ne emb hemb
    hτ fun _ => rfl, ⟨fun p => ?_, fun p q h => ?_⟩, fun j => hemb ((hτ _).trans ?_)⟩
  · have := hlab.1 (emb p)
    rw [← hτ, hbase, hbase] at this
    exact Sum.inl.inj this
  · exact sameCycle_of_injective emb hemb hτ (hlab.2 _ _ (by rw [hbase, hbase, h]))
  · have h1 : ∀ i b, emb (.inr i, true) ≠ (M.root, b) := fun i b h =>
      hroot (.inr i) (Prod.ext_iff.1 h).1
    have h2 : M.σ y = emb (.inr ⟨0, j.pos⟩, true) := apply_root_false M (hf ▸ j.pos)
    have h3 : M.σ (emb (.inr j, true)) = _ := apply_front M (j := j.1) (by omega)
    rw [skip_apply _ (h1 _ _), skip_apply _ (h1 _ _), skip_apply _ hxy.symm, apply_root]
    by_cases hj : j.1 + 1 = f.length
    · rw [dif_neg (by omega)] at h3
      rw [if_pos h3, if_pos rfl, h2, if_neg (h1 _ _)]
      exact congrArg (fun i => emb (.inr i, true)) (Fin.ext (by rw [val_finRotate, if_pos hj]))
    · rw [dif_pos (by omega)] at h3
      replace h3 := h3.trans (c := emb (.inr ⟨j.1 + 1, by omega⟩, true)) rfl
      rw [h3, if_neg (h1 _ _), if_neg (h1 _ _)]
      exact congrArg (fun i => emb (.inr i, true)) (Fin.ext (by rw [val_finRotate, if_neg hj]))

/-- A map of genus zero with more edges, whose darts are alone. -/
theorem exists_spare {ι W : Type*} [Finite ι] {τ : Perm (ι × Bool)} {base : ι × Bool → W}
    (h : IsGenusZero τ (edgeFlip ι)) (hb : IsCycleLabelling τ base) (κ : Type*) [Finite κ] :
    ∃ (σ : Perm ((ι ⊕ κ) × Bool)) (base' : (ι ⊕ κ) × Bool → W ⊕ ((ι ⊕ κ) × Bool)),
      IsGenusZero σ (edgeFlip _) ∧ IsCycleLabelling σ base' ∧
        (∀ e b, σ (.inl e, b) = (.inl (τ (e, b)).1, (τ (e, b)).2)) ∧
        (∀ e b, base' (.inl e, b) = .inl (base (e, b))) ∧
        ∀ i b, base' (.inr i, b) = .inr (.inr i, b) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let S := sumProdDistrib ι κ Bool
  let σ := S.symm.permCongr (Equiv.sumCongr τ 1)
  have hσ : ∀ d, S (σ d) = Equiv.sumCongr τ 1 (S d) := fun d => by simp [σ, permCongr_apply]
  have h1 : ∀ d, Equiv.sumCongr (edgeFlip ι) (edgeFlip κ)
      (Equiv.sumCongr (edgeFlip ι) (edgeFlip κ) d) = d := by
    rintro (d | d)
    exacts [congrArg Sum.inl (edgeFlip_edgeFlip d), congrArg Sum.inr (edgeFlip_edgeFlip d)]
  have h2 : ∀ d, Equiv.sumCongr (edgeFlip ι) (edgeFlip κ) d ≠ d := by
    rintro (d | d) hd
    exacts [edgeFlip_ne d (Sum.inl.inj hd), edgeFlip_ne d (Sum.inr.inj hd)]
  have h3 : IsGenusZero (Equiv.sumCongr τ 1) (Equiv.sumCongr (edgeFlip ι) (edgeFlip κ)) := by
    rw [isGenusZero_iff_euler _ _ h1 h2, ← hasFacePotentials_iff_euler _ _ h1 h2,
      ← hasPotentials_iff_hasFacePotentials]
    exact (hasPotentials_of_euler _ _ edgeFlip_edgeFlip edgeFlip_ne
      ((isGenusZero_iff_euler _ _ edgeFlip_edgeFlip edgeFlip_ne).1 h)).sumCongr
        (hasPotentials_of_euler _ _ edgeFlip_edgeFlip edgeFlip_ne
          ((isGenusZero_iff_euler _ _ edgeFlip_edgeFlip edgeFlip_ne).1
            (isGenusZero_one_prodCongr_boolNot κ)))
  refine ⟨σ, Sum.map base (Prod.map .inr id) ∘ S,
    h3.of_injective h1 h2 edgeFlip_edgeFlip edgeFlip_ne S S.injective hσ ?_,
    ⟨fun d => ?_, fun d d' hdd => sameCycle_of_injective S S.injective hσ ?_⟩, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨e | e, b⟩ <;> rfl
  · rw [Function.comp_apply, hσ, Function.comp_apply]
    rcases S d with d | d
    exacts [congrArg Sum.inl (hb.1 d), rfl]
  · rw [Function.comp_apply, Function.comp_apply] at hdd
    revert hdd
    generalize S d = e
    generalize S d' = e'
    rcases e with e | e <;> rcases e' with e' | e' <;> intro hdd
    · obtain ⟨i, hi⟩ := hb.2 e e' (Sum.inl.inj hdd)
      exact ⟨i, (congrArg (fun p : Perm _ => p (.inl e))
        (map_zpow (Perm.sumCongrHom _ (κ × Bool)) (τ, 1) i).symm).trans (congrArg Sum.inl hi)⟩
    · simp at hdd
    · simp at hdd
    · rw [Sum.inr_injective.prodMap Function.injective_id (Sum.inr.inj hdd)]

/-- The values of a function on a list, listed by the places. -/
theorem map_finRange {α β : Type*} (l : List α) {g : α → β} {h : Fin l.length → β}
    (hg : ∀ i, h i = g (l.get i)) : (List.finRange l.length).map h = l.map g := by
  rw [funext hg]
  exact (List.map_map ..).symm.trans (congrArg (List.map g) (List.map_get_finRange l))

/-- A map of the graph with the apex, with the loop and spare edges. -/
theorem isPlaneFrontier_of_hasApexMap (h : HasApexMap es f) : IsPlaneFrontier es f := by
  obtain ⟨τ, hg, hb, hap⟩ := h
  intro k
  obtain ⟨σ₀, base₀, hg₀, hb₀, hσ₀, hl, hr⟩ := exists_spare hg hb (Fin (k + 1))
  let D := ((Fin es.length ⊕ Fin f.length) ⊕ Fin (k + 1)) × Bool
  let x : D := (.inr 0, true)
  let y : D := (.inr 0, false)
  let c (j : Fin f.length) : D := (.inl (.inr j), true)
  have hc : ∀ j, σ₀ (c j) = c (finRotate _ j) := fun j => by rw [hσ₀, hap]
  have hsp : ∀ i b d, base₀ d = base₀ (.inr i, b) → d = (.inr i, b) := by
    rintro i b ⟨e | i', b'⟩ h
    · rw [hl, hr] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [hr, hr] at h
      exact Sum.inr.inj h
  obtain ⟨σ₁, hg₁, hb₁, hx₁, hc₁⟩ : ∃ σ₁ : Perm D,
      IsGenusZero σ₁ (edgeFlip _) ∧ IsCycleLabelling σ₁ (Function.update base₀ x (.inl none)) ∧
      (σ₁ x = if h : 0 < f.length then c ⟨0, h⟩ else x) ∧
      ∀ j : Fin f.length, σ₁ (c j) = if h : j.1 + 1 < f.length then c ⟨j.1 + 1, h⟩ else x := by
    have h0 : σ₀ x = x := hb₀.apply_eq_self (hsp 0 true)
    by_cases hf : 0 < f.length
    · let a := c ⟨f.length - 1, by omega⟩
      have ha : ∀ b, a ≠ (.inr 0, b) := fun b h => Sum.inl_ne_inr (Prod.ext_iff.1 h).1
      refine ⟨σ₀ * swap a x, hg₀.mul_swap_left_of_not_rel edgeFlip_edgeFlip fun hS => ?_, ?_, ?_,
        fun j => ?_⟩
      · exact (eq_or_eq_of_sup_rel_of_fixed edgeFlip_edgeFlip h0 (hb₀.apply_eq_self (hsp 0 false))
          hS).elim (ha true) (ha false)
      · have h1 := hb₀.mul_swap_update (hsp 0 true) (ha true)
        rwa [hl] at h1
      · rw [Perm.mul_swap_apply_right, hc, dif_pos hf]
        exact congrArg c (Fin.ext (by rw [val_finRotate, if_pos (by simp; omega)]))
      · by_cases hj : j.1 + 1 < f.length
        · rw [dif_pos hj, Perm.mul_swap_apply_of_ne_of_ne _ (fun h => ?_) (fun h => ?_), hc]
          · exact congrArg c (Fin.ext (by rw [val_finRotate, if_neg (by omega)]))
          · have h1 := Fin.ext_iff.1 (Sum.inr.inj (Sum.inl.inj (Prod.ext_iff.1 h).1))
            simp at h1
            omega
          · exact Sum.inl_ne_inr (Prod.ext_iff.1 h).1
        · rw [dif_neg hj, show j = ⟨f.length - 1, by omega⟩ from Fin.ext (by simp; omega)]
          exact (Perm.mul_swap_apply_left ..).trans h0
    · refine ⟨σ₀, hg₀, hb₀.update (hsp 0 true) fun d => ?_, by rw [h0, dif_neg hf], fun j =>
        (hf j.pos).elim⟩
      rcases d with ⟨(i | j) | i, b⟩
      · rw [hl]
        exact fun h => Option.some_ne_none _ (Sum.inl.inj h)
      · exact (hf j.pos).elim
      · rw [hr]
        exact Sum.inr_ne_inl
  have hxy : x ≠ y := fun h => Bool.noConfusion (Prod.ext_iff.1 h).2
  have hby : Function.update base₀ x (.inl none) y = .inr y :=
    (Function.update_of_ne hxy.symm _ _).trans (hr _ _)
  have hy : ∀ d, Function.update base₀ x (.inl none) d = Function.update base₀ x (.inl none) y →
      d = y := fun d h => by
    rw [hby] at h
    by_cases hd : d = x
    · rw [hd, Function.update_self] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [Function.update_of_ne hd] at h
      exact hsp 0 false d (h.trans (hr 0 false).symm)
  have hy₁ : σ₁ y = y := hb₁.apply_eq_self hy
  have hb₂ := hb₁.mul_swap_update hy hxy
  rw [Function.update_self] at hb₂
  have hl₂ : ∀ e b, Function.update (Function.update base₀ x (.inl none)) y (.inl none)
      (.inl e, b) = .inl (dartEnd es f (e, b)) := fun e b =>
    (Function.update_of_ne (fun h => Sum.inl_ne_inr (Prod.ext_iff.1 h).1) _ _).trans
      ((Function.update_of_ne (fun h => Sum.inl_ne_inr (Prod.ext_iff.1 h).1) _ _).trans (hl e b))
  refine ⟨{ ι := (Fin es.length ⊕ Fin f.length) ⊕ Fin (k + 1)
            σ := σ₁ * swap x y
            base := _
            root := .inr 0
            real := (List.finRange _).map (.inl ∘ .inl)
            front := (List.finRange _).map (.inl ∘ .inr)
            nodup := ?_
            genusZero := hg₁.mul_swap_left_of_sameCycle_face edgeFlip_edgeFlip
              (fun h => hxy (eq_of_sameCycle_of_apply_eq hy₁ h))
              (sameCycle_of_apply_eq (f := σ₁ * edgeFlip _) (a := x) hy₁).symm
            labelling := hb₂
            base_root := ?_
            base_real := ?_
            base_front := ?_
            base_apex := ?_
            base_spare := ?_
            chain := ?_ }, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp, (List.nodup_finRange _).map (Sum.inl_injective.comp Sum.inl_injective),
      (List.nodup_finRange _).map (Sum.inl_injective.comp Sum.inr_injective), by simp⟩
  · rintro (_ | _)
    · exact Function.update_self ..
    · exact (Function.update_of_ne hxy _ _).trans (Function.update_self ..)
  · rw [List.map_map]
    exact map_finRange es fun i => Prod.ext (hl₂ _ _) (hl₂ _ _)
  · rw [List.map_map]
    exact map_finRange f fun i => hl₂ _ _
  · intro j hj
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    exact hl₂ _ _
  · rintro ((i | i) | i) h1 h2 h3 b
    · exact (h2 (List.mem_map_of_mem (List.mem_finRange i))).elim
    · exact (h3 (List.mem_map_of_mem (List.mem_finRange i))).elim
    · exact (Function.update_of_ne (fun h => h1 (Prod.ext_iff.1 h).1) _ _).trans
        ((Function.update_of_ne (fun h => h1 (Prod.ext_iff.1 h).1) _ _).trans (hr i b))
  · rw [List.isChain_iff_getElem]
    rintro (_ | i) hi
    · refine (Perm.mul_swap_apply_right ..).trans (hx₁.trans ?_)
      simp [List.getElem_append]
      rfl
    · have h1 : i < f.length := by simp at hi; omega
      have h2 : (σ₁ * swap x y) (c ⟨i, h1⟩) = _ := (Perm.mul_swap_apply_of_ne_of_ne _
        (fun h => Sum.inl_ne_inr (Prod.ext_iff.1 h).1)
        (fun h => Sum.inl_ne_inr (Prod.ext_iff.1 h).1)).trans (hc₁ ⟨i, h1⟩)
      simpa [List.getElem_append, h1] using h2
  · simp [Nat.card_eq_fintype_card]
    omega

/-- **Plane graphs with a frontier.** The graph of an edge list is a circular planar graph whose
boundary vertices are the entries of a list if and only if the list has no repeated entry and the
graph is plane with this list as its frontier. -/
theorem isCircularPlanar_iff_isPlaneFrontier (es : List (Fin n × Fin n)) (f : List (Fin n)) :
    IsCircularPlanar (Code.toGraph es) f.get ↔ f.Nodup ∧ IsPlaneFrontier es f :=
  (isCircularPlanar_iff es f).trans (and_congr_right fun _ =>
    ⟨isPlaneFrontier_of_hasApexMap, hasApexMap_of_isPlaneFrontier⟩)

end Published3.Links.PlaneFrontier
