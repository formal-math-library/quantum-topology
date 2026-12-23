import Canon.Lemmas.GarsideBaxter.Polyhedron.Collapse
import Canon.Lemmas.GarsideBaxter.Polyhedron.Flag
import Canon.Lemmas.GarsideBaxter.Retraction.Rank

/-!
# The retraction onto the complex of inner words

Let the interval of a frame lift to a group, the lift being multiplicative where the lengths add,
graded by a degree and remembering products. The faces of the flag complex of the lifts are the
chains of the words, each in one way. The matching of the words outside the inner ones gives a
matching of the faces outside the flag complex of the lifts of the elements with near left
complement, so the two complexes are finitely null together.

* `GarsideBaxter.Retraction.Frame.IsLift`: lifts of the interval.
* `GarsideBaxter.Retraction.Frame.chain`: the chain of a word.
* `GarsideBaxter.Retraction.Frame.isFinitelyNull_flag_iff`: the retraction.
-/

open GarsideBaxter.Polyhedron

namespace GarsideBaxter.Retraction.Frame

variable {W G : Type*} [Group W] [Group G] (F : Frame W)

/-- A lift of the interval to a group with a degree. -/
structure IsLift (φ : W → G) (deg : G →* Multiplicative ℤ) : Prop where
  /-- The lift is multiplicative where the lengths add. -/
  map_mul : ∀ a b, F.Le a (a * b) → F.Le (a * b) F.w → φ (a * b) = φ a * φ b
  /-- The degree of a lift is the length. -/
  deg_map : ∀ a, F.Le a F.w → (deg (φ a)).toAdd = F.len a
  /-- The lift remembers products. -/
  eq_of_mul : ∀ a b c, F.Le a F.w → F.Le b F.w → F.Le c F.w → φ a * φ b = φ c → a * b = c

variable {F} {φ : W → G} {deg : G →* Multiplicative ℤ}

/-- The lift of one is one. -/
theorem IsLift.map_one (hφ : F.IsLift φ deg) : φ 1 = 1 := by
  simpa using hφ.map_mul 1 1 (by simpa using F.le_refl 1) (by simpa using F.one_le F.w)

/-- The lift is injective on the interval. -/
theorem IsLift.injective (hφ : F.IsLift φ deg) {a b : W} (ha : F.Le a F.w) (hb : F.Le b F.w)
    (h : φ a = φ b) : a = b := by
  simpa using hφ.eq_of_mul a 1 b ha (F.one_le _) hb (by rw [hφ.map_one, mul_one, h])

/-- An element below a right factor gives one between. -/
theorem Le.mul_left {x y u : W} (h : F.Le x (x * y)) (hu : F.Le u y) :
    F.Le x (x * u) ∧ F.Le (x * u) (x * y) := by
  have h1 := F.len_mul_le x u
  have h2 := F.len_mul_le (x * u) (u⁻¹ * y)
  rw [mul_assoc, mul_inv_cancel_left] at h2
  unfold Le at *
  rw [inv_mul_cancel_left] at h ⊢
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  omega

/-- A smaller element has a larger left complement. -/
theorem Le.complement {u v : W} (h : F.Le v u) (hu : F.Le u F.w) :
    F.Le (F.w * u⁻¹) (F.w * v⁻¹) := by
  have h1 := F.le_iff_right.1 h
  have h2 := F.le_iff_right.1 hu
  have h3 := F.le_iff_right.1 (h.trans hu)
  rw [Le, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  omega

/-- The product of a head and a tail of a word. -/
theorem IsWord.cons {x : W} {l : List W} (h : F.IsWord (x :: l)) :
    F.IsWord l ∧ F.Le x (x * l.prod) ∧ F.Le x F.w ∧ F.Le l.prod (x * l.prod) := by
  have h1 : F.Le ([x].prod) ([x] ++ l).prod := Exact.le_of_append h.2.1
  have h2 : F.Le l.prod ([x] ++ l).prod := Exact.le_of_append_right h.2.1
  simp only [List.singleton_append, List.prod_cons, List.prod_nil, mul_one] at h1 h2
  exact ⟨(h.of_isInfix (List.infix_cons (List.infix_refl l))).1, h1, h.le_w List.mem_cons_self, h2⟩

open Classical in
/-- The chain of a list of elements from a point. -/
noncomputable def chain (φ : W → G) : G → List W → Finset G
  | g, [] => {g}
  | g, x :: l => insert g (chain φ (g * φ x) l)

omit [Group W] in
/-- The chain contains its origin. -/
theorem self_mem_chain (φ : W → G) (g : G) (l : List W) : g ∈ chain φ g l := by
  cases l <;> simp [chain]

/-- The points of a chain are reached from its origin by elements below the product. -/
theorem IsLift.exists_of_mem_chain (hφ : F.IsLift φ deg) {g : G} {l : List W} (hl : F.IsWord l)
    {b : G} (hb : b ∈ chain φ g l) : ∃ u, F.Le u l.prod ∧ b = g * φ u := by
  classical
  induction l generalizing g with
  | nil => exact ⟨1, F.one_le _, by simpa [chain, hφ.map_one] using hb⟩
  | cons x l ih =>
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨1, F.one_le _, by rw [hφ.map_one, mul_one]⟩
    obtain ⟨hl', hx, -, -⟩ := hl.cons
    obtain ⟨u, hu, rfl⟩ := ih hl' hb
    obtain ⟨h1, h2⟩ := hx.mul_left hu
    refine ⟨x * u, by rwa [List.prod_cons], ?_⟩
    rw [hφ.map_mul x u h1 (h2.trans (by simpa using hl.2.2)), mul_assoc]

/-- The origin of a chain is not in the chain of the tail. -/
theorem IsLift.notMem_chain (hφ : F.IsLift φ deg) {g : G} {x : W} {l : List W}
    (hl : F.IsWord (x :: l)) : g ∉ chain φ (g * φ x) l := fun hg => by
  obtain ⟨hl', -, hxw, -⟩ := hl.cons
  obtain ⟨u, hu, h⟩ := hφ.exists_of_mem_chain hl' hg
  have := F.len_pos (hl.1 x List.mem_cons_self)
  have h' := congrArg (fun a => (deg a).toAdd) h
  simp only [_root_.map_mul, toAdd_mul, hφ.deg_map x hxw,
    hφ.deg_map u (hu.trans hl'.2.2)] at h'
  omega

/-- The chain of a word has one point more than letters. -/
theorem IsLift.card_chain (hφ : F.IsLift φ deg) {g : G} {l : List W} (hl : F.IsWord l) :
    (chain φ g l).card = l.length + 1 := by
  induction l generalizing g with
  | nil => simp [chain]
  | cons x l ih =>
    classical
    rw [chain, Finset.card_insert_of_notMem (hφ.notMem_chain hl), ih hl.cons.1, List.length_cons]

/-- The last point of a chain. -/
theorem IsLift.mul_prod_mem_chain (hφ : F.IsLift φ deg) {g : G} {l : List W} (hl : F.IsWord l) :
    g * φ l.prod ∈ chain φ g l := by
  classical
  induction l generalizing g with
  | nil => simp [chain, hφ.map_one]
  | cons x l ih =>
    obtain ⟨hl', hx, -, -⟩ := hl.cons
    rw [List.prod_cons, hφ.map_mul x l.prod hx (by simpa using hl.2.2), ← mul_assoc]
    exact Finset.mem_insert_of_mem (ih hl')

/-- The quotient of two points of a chain lifts an element below the product. -/
theorem IsLift.exists_quotient (hφ : F.IsLift φ deg) {g : G} {l : List W} (hl : F.IsWord l)
    {a b : G} (ha : a ∈ chain φ g l) (hb : b ∈ chain φ g l) :
    ∃ v, F.Le v l.prod ∧ (a⁻¹ * b = φ v ∨ b⁻¹ * a = φ v) := by
  classical
  induction l generalizing g with
  | nil =>
    simp only [chain, Finset.mem_singleton] at ha hb
    exact ⟨1, F.one_le _, Or.inl (by rw [ha, hb, hφ.map_one, inv_mul_cancel])⟩
  | cons x l ih =>
    obtain ⟨u, hu, hbu⟩ := hφ.exists_of_mem_chain hl hb
    obtain ⟨u', hu', hau⟩ := hφ.exists_of_mem_chain hl ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ⟨u, hu, Or.inl (by rw [hbu, inv_mul_cancel_left])⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨u', hu', Or.inr (by rw [hau, inv_mul_cancel_left])⟩
    obtain ⟨v, hv, h⟩ := ih hl.cons.1 ha hb
    refine ⟨v, hv.trans ?_, h⟩
    rw [List.prod_cons]
    exact hl.cons.2.2.2

/-- A chain determines its origin and its word. -/
theorem IsLift.chain_injective (hφ : F.IsLift φ deg) {g g' : G} {l l' : List W}
    (hl : F.IsWord l) (hl' : F.IsWord l') (h : chain φ g l = chain φ g' l') :
    g = g' ∧ l = l' := by
  induction l generalizing g g' l' with
  | nil =>
    have hc := congrArg Finset.card h
    rw [hφ.card_chain hl, hφ.card_chain hl'] at hc
    obtain rfl : l' = [] := List.eq_nil_of_length_eq_zero (by simpa using hc.symm)
    simpa [chain] using h
  | cons x l ih =>
    have hc := congrArg Finset.card h
    rw [hφ.card_chain hl, hφ.card_chain hl'] at hc
    obtain ⟨y, l', rfl⟩ : ∃ y t, l' = y :: t := List.exists_cons_of_ne_nil (by
      rintro rfl
      simp at hc)
    obtain ⟨u, hu, hgu⟩ := hφ.exists_of_mem_chain hl (b := g') (h ▸ self_mem_chain φ g' _)
    obtain ⟨u', hu', hgu'⟩ := hφ.exists_of_mem_chain hl' (b := g) (h ▸ self_mem_chain φ g _)
    have h1 := congrArg (fun a => (deg a).toAdd) hgu
    have h2 := congrArg (fun a => (deg a).toAdd) hgu'
    simp only [_root_.map_mul, toAdd_mul, hφ.deg_map u (hu.trans hl.2.2),
      hφ.deg_map u' (hu'.trans hl'.2.2)] at h1 h2
    obtain rfl : g = g' := by
      rw [hgu, F.eq_one_of_len u (by omega), hφ.map_one, mul_one]
    classical
    have h' := congrArg (·.erase g) h
    simp only [chain, Finset.erase_insert (hφ.notMem_chain hl),
      Finset.erase_insert (hφ.notMem_chain hl')] at h'
    obtain ⟨hxy, rfl⟩ := ih hl.cons.1 hl'.cons.1 h'
    rw [hφ.injective hl.cons.2.2.1 hl'.cons.2.2.1 (mul_left_cancel hxy)]
    exact ⟨rfl, rfl⟩

/-- Every face of the flag complex of the lifts is the chain of a word. -/
theorem IsLift.exists_chain (hφ : F.IsLift φ deg) {σ : Finset G}
    (hσ : σ ∈ (flag (φ '' {u | F.Le u F.w})).faces) :
    ∃ g l, F.IsWord l ∧ σ = chain φ g l := by
  classical
  have h1 : (1 : G) ∈ φ '' {u | F.Le u F.w} := ⟨1, F.one_le _, hφ.map_one⟩
  have hdeg : ∀ x ∈ φ '' {u | F.Le u F.w}, x ≠ 1 → 0 < (deg x).toAdd := by
    rintro _ ⟨u, hu, rfl⟩ hx
    rw [hφ.deg_map u hu]
    exact Int.natCast_pos.2 (F.len_pos fun h => hx (by rw [h, hφ.map_one]))
  induction σ using Finset.strongInduction with
  | _ σ ih =>
    obtain ⟨g, hg, hleast⟩ := exists_least_of_mem_flag h1 hdeg hσ
    rcases (σ.erase g).eq_empty_or_nonempty with he | hne
    · refine ⟨g, [], ⟨by simp, by simp [Exact, F.len_one], F.one_le _⟩, ?_⟩
      rw [← Finset.insert_erase hg, he]
      rfl
    obtain ⟨h, l, hl, he⟩ := ih _ (Finset.erase_ssubset hg)
      ((flag _).isRelLowerSet_faces hσ |>.2 (Finset.erase_subset _ _) hne)
    have hmem : ∀ b ∈ chain φ h l, b ≠ g ∧ b ∈ σ := fun b hb => Finset.mem_erase.1 (he ▸ hb)
    obtain ⟨hhg, hh⟩ := hmem h (self_mem_chain φ h l)
    obtain ⟨x, hxw, hx⟩ := hleast h hh
    obtain ⟨c, hcw, hc⟩ := hleast _ (hmem _ (hφ.mul_prod_mem_chain hl)).2
    rw [← mul_assoc, ← hx] at hc
    have hmul : x * l.prod = c := hφ.eq_of_mul _ _ _ hxw hl.2.2 hcw hc.symm
    have hd := congrArg (fun a => (deg a).toAdd) hc
    simp only [_root_.map_mul, toAdd_mul, hφ.deg_map x hxw, hφ.deg_map c hcw,
      hφ.deg_map l.prod hl.2.2] at hd
    have hx1 : x ≠ 1 := fun h' => hhg (by
      rwa [h', hφ.map_one, eq_comm, inv_mul_eq_one, eq_comm] at hx)
    refine ⟨g, x :: l, ⟨?_, ?_, by rwa [List.prod_cons, hmul]⟩, ?_⟩
    · simpa [hx1] using hl.1
    · have := hl.2.1
      rw [Exact, List.prod_cons, hmul, List.map_cons, List.sum_cons]
      rw [Exact] at this
      omega
    · rw [chain, hx, mul_inv_cancel_left, ← he, Finset.insert_erase hg]

/-- The chain of a word is a face. -/
theorem IsLift.chain_mem (hφ : F.IsLift φ deg) (g : G) {l : List W} (hl : F.IsWord l) :
    chain φ g l ∈ (flag (φ '' {u | F.Le u F.w})).faces :=
  ⟨⟨g, self_mem_chain φ g l⟩, fun _ ha _ hb =>
    let ⟨v, hv, h⟩ := hφ.exists_quotient hl ha hb
    h.imp (fun h => ⟨v, hv.trans hl.2.2, h.symm⟩) fun h => ⟨v, hv.trans hl.2.2, h.symm⟩⟩

/-- The chains of inner words are the faces over the elements with near left complement. -/
theorem IsLift.chain_mem_iff (hφ : F.IsLift φ deg) (g : G) {l : List W} (hl : F.IsWord l) :
    chain φ g l ∈ (flag (φ '' {u | F.Le u F.w ∧ F.Near (F.w * u⁻¹)})).faces ↔ F.IsInner l := by
  constructor
  · intro h
    obtain ⟨v, ⟨hvw, hv⟩, hvl⟩ : ∃ v, (F.Le v F.w ∧ F.Near (F.w * v⁻¹)) ∧
        (φ v = φ l.prod ∨ φ v = (φ l.prod)⁻¹) := by
      rcases h.2 g (self_mem_chain φ g l) _ (hφ.mul_prod_mem_chain hl) with
        ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      · exact ⟨v, hv, Or.inl (by rwa [inv_mul_cancel_left] at e)⟩
      · exact ⟨v, hv, Or.inr (by rwa [mul_inv_rev, inv_mul_cancel_right] at e)⟩
    suffices v = l.prod by rwa [IsInner, ← this]
    rcases hvl with e | e
    · exact hφ.injective hvw hl.2.2 e
    · have hd := congrArg (fun a => (deg a).toAdd) e
      simp only [map_inv, toAdd_inv, hφ.deg_map v hvw, hφ.deg_map l.prod hl.2.2] at hd
      rw [F.eq_one_of_len v (by omega), F.eq_one_of_len l.prod (by omega)]
  · intro h
    refine ⟨⟨g, self_mem_chain φ g l⟩, fun _ ha _ hb => ?_⟩
    obtain ⟨v, hv, e⟩ := hφ.exists_quotient hl ha hb
    obtain ⟨n, hn, hnw⟩ := h
    have : v ∈ {u | F.Le u F.w ∧ F.Near (F.w * u⁻¹)} :=
      ⟨hv.trans hl.2.2, n, hn.mono (hv.complement hl.2.2), hnw⟩
    exact e.imp (fun e => ⟨v, this, e.symm⟩) fun e => ⟨v, this, e.symm⟩

/-- A split is a face. -/
theorem Split.face {l m : List W} (h : F.Split l m) : Face l m 1 := by
  suffices ∃ a c : List W, ∃ x y : W, l = a ++ x :: y :: c ∧ m = a ++ (x * y) :: c by
    obtain ⟨a, c, x, y, rfl, rfl⟩ := this
    exact .merge
  induction h with
  | @here g z l _ _ => exact ⟨[], l, g, z, rfl, rfl⟩
  | @cons p x y l m _ _ _ ih =>
    obtain ⟨a, c, x', y', hl, hm⟩ := ih
    exact ⟨p :: a, c, x', y', by rw [hl]; rfl, by rw [hm]; rfl⟩

/-- The smaller word of a pair is a face of the larger one. -/
theorem Matched.face {l m : List W} {a : W} (h : F.Matched l m a) : Face l m a := by
  cases h with
  | dropLast => exact .dropLast
  | tail => exact .dropFirst
  | merge _ _ _ hs => exact hs.face

/-- A face of a full word is a word. -/
theorem Face.isWord {l m : List W} {a : W} (h : Face l m a) (hl : F.IsFull l) : F.IsWord m := by
  cases h with
  | dropFirst => exact hl.tail.1
  | dropLast => exact hl.dropLast.1
  | merge => exact hl.1.merge

/-- The chain of a face lies in the chain of the word, and the face has one letter less. -/
theorem IsLift.chain_face (hφ : F.IsLift φ deg) {g : G} {l m : List W} {a : W}
    (h : Face l m a) (hl : F.IsWord l) :
    chain φ (g * φ a) m ⊆ chain φ g l ∧ m.length + 1 = l.length := by
  classical
  cases h with
  | dropFirst => exact ⟨Finset.subset_insert _ _, rfl⟩
  | @dropLast x _ =>
    refine ⟨?_, by simp⟩
    rw [hφ.map_one, mul_one]
    clear hl
    induction m generalizing g with
    | nil => simp [chain]
    | cons y m ih => exact Finset.insert_subset_insert _ ih
  | @merge p c x y =>
    refine ⟨?_, by simp; omega⟩
    rw [hφ.map_one, mul_one]
    induction p generalizing g with
    | nil =>
      obtain ⟨hxy, -, hle⟩ := IsWord.pair (a := []) hl
      have he : φ (x * y) = φ x * φ y := hφ.map_mul x y (by simpa using hxy.cons.2.1) hle
      simp only [List.nil_append, chain, he, ← mul_assoc]
      exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    | cons p₀ p ih => exact Finset.insert_subset_insert _ (ih hl.cons.1)

open Classical in
/-- A chain without one of its points is the chain of a face. -/
theorem IsLift.exists_face (hφ : F.IsLift φ deg) {g b : G} {l : List W} (hl : F.IsWord l)
    (hne : l ≠ []) (hb : b ∈ chain φ g l) :
    ∃ m a, Face l m a ∧ (chain φ g l).erase b = chain φ (g * φ a) m := by
  induction l generalizing g with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    have hg := hφ.notMem_chain (g := g) hl
    rw [chain] at hb ⊢
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact ⟨l, x, .dropFirst, Finset.erase_insert hg⟩
    have hbg : g ≠ b := fun h => hg (h ▸ hb')
    rw [Finset.erase_insert_of_ne hbg]
    rcases l with _ | ⟨y, l⟩
    · simp only [chain, Finset.mem_singleton] at hb' ⊢
      exact ⟨[], 1, .dropLast (l := []), by simp [chain, hb', hφ.map_one]⟩
    obtain ⟨m, a, hf, he⟩ := ih hl.cons.1 (List.cons_ne_nil _ _) hb'
    rw [he]
    generalize hk : y :: l = k at hf
    cases hf with
    | dropFirst =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hk
      refine ⟨(x * y) :: l, 1, .merge (a := []), ?_⟩
      obtain ⟨hxy, -, hle⟩ := IsWord.pair (a := []) hl
      rw [hφ.map_one, mul_one, chain, hφ.map_mul x y (by simpa using hxy.cons.2.1) hle, mul_assoc]
    | @dropLast z _ =>
      exact ⟨x :: m, 1, .dropLast (l := x :: m), by simp [chain, hφ.map_one]⟩
    | @merge p c u v =>
      exact ⟨x :: (p ++ (u * v) :: c), 1, .merge (a := x :: p),
        by simp [chain, hφ.map_one]⟩

/-- The pairs of faces given by the matching. -/
abbrev Pair (F : Frame W) (G : Type*) :=
  {p : G × List W × List W × W // F.Matched p.2.1 p.2.2.1 p.2.2.2}

/-- **The retraction.**  The flag complex of the lifts of the interval is finitely null exactly
when that of the lifts of the elements with near left complement is. -/
theorem isFinitelyNull_flag_iff (hφ : F.IsLift φ deg) :
    IsFinitelyNull (flag (φ '' {u | F.Le u F.w})) ↔
      IsFinitelyNull (flag (φ '' {u | F.Le u F.w ∧ F.Near (F.w * u⁻¹)})) := by
  classical
  let lower : F.Pair G → Finset G := fun i => chain φ (i.1.1 * φ i.1.2.2.2) i.1.2.2.1
  let upper : F.Pair G → Finset G := fun i => chain φ i.1.1 i.1.2.1
  have hins : ∀ i, ∃ v ∉ lower i, insert v (lower i) = upper i := fun i => by
    obtain ⟨hsub, hlen⟩ := hφ.chain_face (g := i.1.1) i.2.face i.2.isFull.1
    refine Finset.exists_eq_insert_iff.2 ⟨hsub, ?_⟩
    simp only [lower, upper, hφ.card_chain i.2.right_spec.1, hφ.card_chain i.2.isFull.1, hlen]
  choose v hv hup using hins
  refine isFinitelyNull_iff_of_matching (flag_mono (Set.image_mono fun u h => h.1))
    (fun i => ⟨_, self_mem_chain φ _ _⟩) hv (fun i => ?_)
    (fun i h => i.2.right_spec.2 ((hφ.chain_mem_iff _ i.2.right_spec.1).1 h))
    (fun ρ hρ => ?_) ?_
  · rw [hup]
    exact hφ.chain_mem _ i.2.isFull.1
  · obtain ⟨g, l, hl, rfl⟩ := hφ.exists_chain hρ
    by_cases hi : F.IsInner l
    · exact Or.inl ((hφ.chain_mem_iff g hl).2 hi)
    rcases F.exists_matched hl hi with ⟨m, a, h⟩ | ⟨k, a, h⟩
    · exact Or.inr ⟨⟨(g, l, m, a), h⟩, Or.inr (hup ⟨(g, l, m, a), h⟩).symm⟩
    · exact Or.inr ⟨⟨(g * (φ a)⁻¹, k, l, a), h⟩, Or.inl (by simp)⟩
  · let key : F.Pair G → ℕ ×ₗ (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) := fun i =>
      toLex ((lower i).card, F.rank i.1.2.1)
    refine Subrelation.wf (r := InvImage (· < ·) key) (fun {i j} ⟨hne, hsub⟩ => ?_)
      (InvImage.wf key wellFounded_lt)
    change toLex _ < toLex _
    rw [Prod.Lex.toLex_lt_toLex]
    change lower i ⊆ insert (v j) (lower j) at hsub
    have hcard : (upper j).card = (lower j).card + 1 := by
      rw [← hup, Finset.card_insert_of_notMem (hv j)]
    rw [hup] at hsub
    have hle := Finset.card_le_card hsub
    rcases hle.lt_or_eq with hlt | heq
    swap
    · obtain ⟨-, he⟩ := hφ.chain_injective i.2.right_spec.1 j.2.isFull.1
        (Finset.eq_of_subset_of_card_le hsub heq.ge)
      exact absurd (he ▸ j.2) i.2.not_matched
    rcases (show (lower i).card ≤ (lower j).card by omega).lt_or_eq with h | h
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    obtain ⟨b, hb, hbi⟩ := Finset.exists_eq_insert_iff.2 (⟨hsub, by omega⟩ :
      lower i ⊆ upper j ∧ (lower i).card + 1 = (upper j).card)
    have hjne : j.1.2.1 ≠ [] := j.2.isFull.ne_nil F.w_ne_one
    obtain ⟨m, a, hface, he⟩ := hφ.exists_face (g := j.1.1) j.2.isFull.1 hjne (b := b)
      (show b ∈ upper j from hbi ▸ Finset.mem_insert_self b _)
    replace he : chain φ (i.1.1 * φ i.1.2.2.2) i.1.2.2.1 = chain φ (j.1.1 * φ a) m := by
      rw [← he, show chain φ j.1.1 j.1.2.1 = insert b (lower i) from hbi.symm,
        Finset.erase_insert hb]
    have hm : F.IsWord m := hface.isWord j.2.isFull
    obtain ⟨hg, rfl⟩ := hφ.chain_injective i.2.right_spec.1 hm he
    refine F.rank_lt j.2 hface i.2 fun ⟨he1, he2⟩ => hne ?_
    obtain ⟨hl, ha⟩ := i.2.left_unique (he1 ▸ j.2)
    rw [he2, ha, mul_left_inj] at hg
    exact Subtype.ext (Prod.ext hg (Prod.ext hl (Prod.ext he1 ha)))

end GarsideBaxter.Retraction.Frame
