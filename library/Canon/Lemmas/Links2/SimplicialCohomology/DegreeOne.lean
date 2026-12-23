import Canon.Published2.Topology.SimplicialCohomology
import Mathlib.Data.ZMod.Basic

/-!
# The first simplicial cohomology as functions on edges

The first cohomology of a simplicial complex `K` vanishes exactly when every function `c` on pairs
of points with `c x y + c y z = c x z` on the simplices of `K` is the difference of a function of
the points, on the simplices of `K`.  For coefficients modulo 2 the order of the two points does not
matter, and `c` is a function on the edges with an even total on each triangle.

## Main results

* `Published2.Links.SimplicialCohomology.subsingleton_cohomology_one_iff`
* `Published2.Links.SimplicialCohomology.subsingleton_cohomology_one_zmod_two_iff`
-/

universe u v w

open AbstractSimplicialComplex Finset Published2.SimplicialCohomology

noncomputable section

namespace Published2.Links.SimplicialCohomology

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {R : Type v} [CommRing R]
  {M : Type w} [AddCommGroup M] [Module R M] {q : ℕ}

open Classical in
/-- The value of a cochain on the simplex with a given set of vertices. -/
def value (f : (K.simplicialChainComplex R).X q →ₗ[R] M) (s : Finset V) : M :=
  if h : s ∈ K ∧ s.card = q + 1 then f (Finsupp.single ⟨s, h.1, h.2⟩ 1 : K.Simplex q →₀ R) else 0

/-- The value of a cochain on a simplex. -/
theorem value_vertices (f : (K.simplicialChainComplex R).X q →ₗ[R] M) (s : K.Simplex q) :
    value f s.vertices = f (Finsupp.single s 1 : K.Simplex q →₀ R) :=
  dif_pos ⟨s.mem, s.card_eq⟩

/-- A cochain is determined by its values. -/
theorem value_ext {f g : (K.simplicialChainComplex R).X q →ₗ[R] M}
    (h : ∀ s ∈ K, s.card = q + 1 → value f s = value g s) : f = g :=
  (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ((value_vertices f s).symm.trans
    ((h _ s.mem s.card_eq).trans (value_vertices g s))) :
    (f : (K.Simplex q →₀ R) →ₗ[R] M) = g)

/-- The values of a cochain can be prescribed. -/
theorem exists_value_eq (φ : Finset V → M) :
    ∃ f : (K.simplicialChainComplex R).X q →ₗ[R] M, ∀ s ∈ K, s.card = q + 1 → value f s = φ s :=
  ⟨(Finsupp.linearCombination R fun s => φ s.vertices : (K.Simplex q →₀ R) →ₗ[R] M),
    fun s hs hc => (value_vertices _ ⟨s, hs, hc⟩).trans
      ((Finsupp.linearCombination_single R (1 : R) _).trans (one_smul R _))⟩

/-- The values of a coboundary are the alternating sums of the values on the faces. -/
theorem value_coboundary (f : (K.simplicialChainComplex R).X q →ₗ[R] M) (s : K.Simplex (q + 1)) :
    value (coboundary K R M q f) s.vertices =
      ∑ m : Fin (q + 2), (-1 : ℤ) ^ (m : ℕ) • value f (s.vertices.erase (s.vertex m)) := by
  have hd : (K.simplicialChainComplex R).d (q + 1) q =
      ModuleCat.ofHom (simplicialBoundaryMap K R q) :=
    ChainComplex.of_d (fun q => ModuleCat.of R (K.Simplex q →₀ R))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap K R q)) q
  rw [value_vertices, coboundary, hd]
  change f (simplicialBoundaryMap K R q (Finsupp.single s 1)) = _
  rw [simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul]
  refine (map_sum f _ _).trans (Finset.sum_congr rfl fun m _ => ?_)
  exact (map_zsmul f _ _).trans (congrArg _ (value_vertices f (s.deleteVertex m)).symm)

/-- The coboundary of a `0`-cochain on an edge. -/
theorem value_coboundary_pair (f : (K.simplicialChainComplex R).X 0 →ₗ[R] M) {a b : V} (hab : a < b)
    (h : {a, b} ∈ K) : value (coboundary K R M 0 f) {a, b} = value f {b} - value f {a} := by
  have hc : ({a, b} : Finset V).card = 2 := card_pair hab.ne
  refine (value_coboundary f ⟨{a, b}, h, hc⟩).trans ?_
  rw [Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • value f (({a, b} : Finset V).erase
      (({a, b} : Finset V).orderEmbOfFin hc 0)) +
    (-1 : ℤ) ^ 1 • value f (({a, b} : Finset V).erase (({a, b} : Finset V).orderEmbOfFin hc 1)) = _
  rw [erase_orderEmbOfFin_pair_zero rfl hab, erase_orderEmbOfFin_pair_one rfl hab]
  simp [sub_eq_add_neg]

/-- The coboundary of a `1`-cochain on a triangle. -/
theorem value_coboundary_triple (f : (K.simplicialChainComplex R).X 1 →ₗ[R] M) {a b c : V}
    (hab : a < b) (hbc : b < c) (h : {a, b, c} ∈ K) :
    value (coboundary K R M 1 f) {a, b, c} = value f {b, c} - value f {a, c} + value f {a, b} := by
  have hc : ({a, b, c} : Finset V).card = 3 :=
    card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩
  refine (value_coboundary f ⟨{a, b, c}, h, hc⟩).trans ?_
  rw [Fin.sum_univ_three]
  change (-1 : ℤ) ^ 0 • value f (({a, b, c} : Finset V).erase
      (({a, b, c} : Finset V).orderEmbOfFin hc 0)) +
    (-1 : ℤ) ^ 1 • value f (({a, b, c} : Finset V).erase
      (({a, b, c} : Finset V).orderEmbOfFin hc 1)) +
    (-1 : ℤ) ^ 2 • value f (({a, b, c} : Finset V).erase
      (({a, b, c} : Finset V).orderEmbOfFin hc 2)) = _
  rw [erase_orderEmbOfFin_triple_zero rfl hab hbc, erase_orderEmbOfFin_triple_one rfl hab hbc,
    erase_orderEmbOfFin_triple_two rfl hab hbc]
  simp [sub_eq_add_neg]

/-- Two different points in increasing order. -/
theorem exists_lt_pair {s : Finset V} (h : s.card = 2) : ∃ a b, a < b ∧ s = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
  rcases lt_or_gt_of_ne hab with h | h
  exacts [⟨a, b, h, rfl⟩, ⟨b, a, h, pair_comm a b⟩]

/-- Three different points in increasing order. -/
theorem exists_lt_triple {s : Finset V} (h : s.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ s = {a, b, c} := by
  refine ⟨_, _, _, (s.orderEmbOfFin h).strictMono (show (0 : Fin 3) < 1 by decide),
    (s.orderEmbOfFin h).strictMono (show (1 : Fin 3) < 2 by decide), ?_⟩
  conv_lhs => rw [← image_orderEmbOfFin_univ s h]
  ext x
  simp only [mem_image, mem_univ, true_and, Fin.exists_fin_succ, mem_insert, mem_singleton,
    eq_comm (a := x), IsEmpty.exists_iff, or_false]
  rfl

variable (K R M) in
/-- The first cohomology vanishes exactly when every function of pairs of points that is additive on
the simplices is a difference on the simplices. -/
theorem subsingleton_cohomology_one_iff : Subsingleton (cohomology K R M 1) ↔
    ∀ c : V → V → M, (∀ x y z, {x, y, z} ∈ K → c x y + c y z = c x z) →
      ∃ φ : V → M, ∀ x y, {x, y} ∈ K → c x y = φ y - φ x := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
  have h0 : ∀ {q : ℕ} (s : Finset V), value (0 : (K.simplicialChainComplex R).X q →ₗ[R] M) s = 0 :=
    fun s => by rw [value]; split_ifs <;> rfl
  constructor
  · intro h c hc
    obtain ⟨f, hf⟩ := exists_value_eq (K := K) (R := R) (q := 1) fun s =>
      if hs : s.Nonempty then c (s.min' hs) (s.max' hs) else 0
    have hf' : ∀ a b, a < b → {a, b} ∈ K → value f {a, b} = c a b := fun a b hab hK => by
      rw [hf _ hK (card_pair hab.ne), dif_pos (insert_nonempty a {b}), min'_pair, max'_pair,
        min_eq_left hab.le, max_eq_right hab.le]
    have hsub : ∀ {s t : Finset V}, s ∈ K → t ⊆ s → t.Nonempty → t ∈ K := fun hs hts ht =>
      (K.isRelLowerSet_faces hs).2 hts ht
    obtain ⟨g, hg⟩ := h (x := f) (value_ext fun s hs h3 => by
      obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_lt_triple h3
      rw [value_coboundary_triple f hxy hyz hs, h0,
        hf' y z hyz (hsub hs (by simp) (by simp)),
        hf' x z (hxy.trans hyz) (hsub hs (by grind) (by simp)),
        hf' x y hxy (hsub hs (by grind) (by simp)), ← hc x y z hs]
      abel)
    refine ⟨fun v => value g {v}, fun x y hxy => ?_⟩
    have hlt : ∀ a b, a < b → {a, b} ∈ K → c a b = value g {b} - value g {a} := fun a b hab hK => by
      rw [← hf' a b hab hK, ← hg, value_coboundary_pair g hab hK]
    have hxx : c x x = 0 := by
      have := hc x x x (by simpa using hsub hxy (t := {x}) (by simp) (by simp))
      simpa using this
    rcases lt_trichotomy x y with h | rfl | h
    · exact hlt x y h hxy
    · rw [hxx, sub_self]
    · have h1 := hc x y x (by rwa [pair_comm y x, insert_eq_of_mem (mem_insert_self x {y})])
      rw [hlt y x h (by rwa [pair_comm]), hxx] at h1
      rw [eq_neg_of_add_eq_zero_left h1, neg_sub]
  · intro h f hf
    have key : ∀ x y z, x < y → y < z → {x, y, z} ∈ K →
        value f {x, y} + value f {y, z} = value f {x, z} := fun x y z hxy hyz hK => by
      have h1 := value_coboundary_triple f hxy hyz hK
      have h2 : coboundary K R M 1 f = 0 := hf
      rw [h2, h0] at h1
      rw [← sub_eq_zero, h1]
      abel
    let c : V → V → M := fun x y =>
      if x < y then value f {x, y} else if y < x then -value f {x, y} else 0
    have hlt : ∀ {x y}, x < y → c x y = value f {x, y} := fun h => if_pos h
    have hgt : ∀ {x y}, x < y → c y x = -value f {x, y} := fun {x y} h => by
      rw [pair_comm]
      exact (if_neg h.not_gt).trans (if_pos h)
    have hc : ∀ x, c x x = 0 := fun x => (if_neg (lt_irrefl x)).trans (if_neg (lt_irrefl x))
    obtain ⟨φ, hφ⟩ := h c fun x y z hK => by
      have hK' : ∀ {a b c : V}, ({a, b, c} : Finset V) = {x, y, z} → {a, b, c} ∈ K :=
        fun h => h ▸ hK
      rcases lt_trichotomy x y with h1 | rfl | h1
      · rcases lt_trichotomy y z with h2 | rfl | h2
        · rw [hlt h1, hlt h2, hlt (h1.trans h2), key x y z h1 h2 hK]
        · rw [hc, add_zero]
        · rcases lt_trichotomy x z with h3 | rfl | h3
          · rw [hlt h1, hgt h2, hlt h3, ← key x z y h3 h2 (hK' (by grind))]
            abel
          · rw [hlt h1, hgt h1, hc, add_neg_cancel]
          · rw [hlt h1, hgt h2, hgt h3, ← key z x y h3 h1 (hK' (by grind))]
            abel
      · rw [hc, zero_add]
      · rcases lt_trichotomy y z with h2 | rfl | h2
        · rcases lt_trichotomy x z with h3 | rfl | h3
          · rw [hgt h1, hlt h2, hlt h3, ← key y x z h1 h3 (hK' (by grind))]
            abel
          · rw [hgt h1, hlt h1, hc, neg_add_cancel]
          · rw [hgt h1, hlt h2, hgt h3, ← key y z x h2 h3 (hK' (by grind))]
            abel
        · rw [hc, add_zero]
        · rw [hgt h1, hgt h2, hgt (h2.trans h1), ← key z y x h2 h1 (hK' (by grind))]
          abel
    obtain ⟨g, hg⟩ := exists_value_eq (K := K) (R := R) (q := 0) fun s => ∑ v ∈ s, φ v
    have hg' : ∀ v, value g {v} = φ v := fun v =>
      (hg _ (K.singleton_mem v) (card_singleton v)).trans (sum_singleton φ v)
    refine ⟨g, value_ext fun s hs h2 => ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := exists_lt_pair h2
    rw [value_coboundary_pair g hxy hs, hg', hg', ← hφ x y hs, hlt hxy]

variable (K) in
/-- The first cohomology with coefficients modulo 2 vanishes exactly when every function on the
edges with an even total on each triangle is the change of a function of the points. -/
theorem subsingleton_cohomology_one_zmod_two_iff :
    Subsingleton (cohomology K (ZMod 2) (ZMod 2) 1) ↔ ∀ c : Finset V → ZMod 2,
      (∀ t ∈ K, t.card = 3 → ∑ v ∈ t, c (t.erase v) = 0) →
        ∃ φ : V → ZMod 2, ∀ e ∈ K, e.card = 2 → c e = ∑ v ∈ e, φ v := by
  have two : ∀ a b : ZMod 2, a - b = b + a := by decide
  have htri : ∀ (c : Finset V → ZMod 2) {x y z : V}, x ≠ y → y ≠ z → x ≠ z →
      ∑ v ∈ ({x, y, z} : Finset V), c (({x, y, z} : Finset V).erase v) =
        c {y, z} + c {x, z} + c {x, y} := fun c x y z h1 h2 h3 => by
    rw [sum_insert (by grind), sum_insert (by grind), sum_singleton, ← add_assoc]
    congr 3 <;> grind
  rw [subsingleton_cohomology_one_iff]
  constructor
  · intro h c hc
    obtain ⟨φ, hφ⟩ := h (fun x y => if x = y then 0 else c {x, y}) fun x y z hK => by
      by_cases h1 : x = y
      · rw [if_pos h1, h1, zero_add]
      by_cases h2 : y = z
      · rw [if_pos h2, h2, add_zero]
      rw [if_neg h1, if_neg h2]
      by_cases h3 : x = z
      · rw [if_pos h3, h3, pair_comm z y, ← two, sub_self]
      · have := hc _ hK (card_eq_three.2 ⟨x, y, z, h1, h3, h2, rfl⟩)
        rw [htri c h1 h2 h3] at this
        rw [if_neg h3, ← sub_eq_zero, two, ← this]
        ring
    refine ⟨φ, fun e he h2 => ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    rw [sum_pair hxy, ← two, ← hφ x y he, if_neg hxy]
  · intro h c hc
    have hxx : ∀ x, c x x = 0 := fun x => by
      simpa using hc x x x (by simp only [pair_eq_singleton]; exact K.singleton_mem x)
    have hcomm : ∀ x y, {x, y} ∈ K → c x y = c y x := fun x y hK => by
      have := hc x y x (by rwa [pair_comm y x, insert_eq_of_mem (mem_insert_self x {y})])
      rw [hxx, ← two, sub_eq_zero] at this
      exact this.symm
    let ψ : Finset V → ZMod 2 := fun e => if he : e.Nonempty then c (e.min' he) (e.max' he) else 0
    have hψ : ∀ {x y}, x < y → ψ {x, y} = c x y := fun {x y} hxy =>
      (dif_pos (insert_nonempty x {y})).trans (by
        rw [min'_pair, max'_pair, min_eq_left hxy.le, max_eq_right hxy.le])
    obtain ⟨φ, hφ⟩ := h ψ fun t ht h3 => by
      obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_lt_triple h3
      rw [htri ψ hxy.ne hyz.ne (hxy.trans hyz).ne, hψ hxy, hψ hyz, hψ (hxy.trans hyz),
        ← hc x y z ht, ← two, ← two]
      ring
    refine ⟨φ, fun x y hK => ?_⟩
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · rw [← hψ hxy, hφ _ hK (card_pair hxy.ne), sum_pair hxy.ne, two]
    · rw [hxx, sub_self]
    · rw [hcomm x y hK, ← hψ hxy, pair_comm, hφ _ hK (card_pair hxy.ne'), sum_pair hxy.ne', two]

end Published2.Links.SimplicialCohomology
