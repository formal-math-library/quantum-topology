/-
The cusp tori in the subdivided triangulation and their fundamental cycles.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspedTriangulation.Complex

/-!
# The cusp tori in the subdivided triangulation

The cusp torus at a cusp is the subcomplex on the vertices with a top label whose flags lie at
that cusp.  Its triangles are the pairs of such a flag and an order of the three dimensions, and
the product of the two signs makes them a cycle when the gluings respect the orientations.

* `CuspedTriangulation.exists_face_of_mem_cuspTorus`: the tori are subcomplexes.
* `CuspedTriangulation.isTriangleSigning_cuspSigning`: the signs.
* `CuspedTriangulation.sum_cuspSigning_incidence_eq_zero`: the signed triangles are a cycle.
-/

noncomputable section

open Equiv Finset Set

namespace TuraevViro.GluedTetrahedra.CuspedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The cusp at the first vertex of a flag. -/
def cuspOf (x : Flag T) : T.Cusp := T.cuspAt x.1 (x.2 0)

/-- Glued vertices lie at one cusp. -/
theorem cuspAt_gluingPerm {t : T.Tet} {a b : Fin 4} (hb : b ≠ a) :
    T.cuspAt (T.neighbourSide t a).1 (T.gluingPerm t a b) = T.cuspAt t b := by
  obtain ⟨f, c, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, c)).1 = t ∧ (T.side (f, c)).2 = a := by simp [hf]
  cases c
  · rw [T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact (Quot.sound ⟨f, rfl, hb, rfl⟩).symm
  · rw [T.neighbourSide_side_true, T.gluingPerm_side_true]
    refine Quot.sound ⟨f, rfl, fun h => hb ?_, by simp⟩
    rw [← T.perm_apex f, ← h, apply_symm_apply]

theorem cuspOf_flagStep {a : Fin 4} (ha : a ≠ 0) (x : Flag T) :
    cuspOf T (flagStep T a x) = cuspOf T x := by
  by_cases ha3 : a = 3
  · subst ha3
    exact cuspAt_gluingPerm T (x.2.injective.ne (by decide))
  · have h : swap a (a + 1) 0 = 0 :=
      (by decide : ∀ a : Fin 4, a ≠ 0 → a ≠ 3 → swap a (a + 1) 0 = 0) a ha ha3
    simp [cuspOf, flagStep, ha3, h]

open Classical in
/-- The cusp of a vertex with a top label. -/
def topCusp : SubVertex T → Option T.Cusp
  | ⟨l, q⟩ => if h : l.2 = true then
      some (Quot.lift (cuspOf T) (fun x y ⟨a, ha, hxy⟩ => hxy ▸ (cuspOf_flagStep T (fun ha0 => by
        subst ha0
        exact Bool.false_ne_true ((show l.2 = false from ha).symm.trans h)) x).symm) q)
    else none

theorem topCusp_vertexOf (l : Label) (x : Flag T) :
    topCusp T (vertexOf T l x) = if l.2 = true then some (cuspOf T x) else none := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [topCusp, vertexOf]

variable (hI : ∀ t a, T.ideal t a)

/-- The cusp torus by weights. -/
theorem mem_cuspTorus_iff (h : T.Cusp) (y : M) :
    y ∈ T.cuspTorus h ↔ ∀ v, weightMap T hI y v ≠ 0 → topCusp T v = some h := by
  classical
  constructor
  · rintro ⟨t, p, a, -, hh, hpa, rfl⟩ v hv
    have hc := comp_sortPerm_mem (hI t) p.2
    set π := sortPerm (p : Fin 4 → ℝ)
    have ha : π 0 = a := by
      by_contra hne
      have h1 : (p : Fin 4 → ℝ) a ≤ (p : Fin 4 → ℝ) (π 0) := by
        simpa using hc.2.1 (Fin.zero_le (π.symm a))
      have h2 := Finset.add_le_sum (f := (p : Fin 4 → ℝ)) (fun i _ => p.2.1.1 i)
        (Finset.mem_univ (π 0)) (Finset.mem_univ a) hne
      rw [p.2.1.2] at h2
      linarith
    have hs : (toCoords ((p : Fin 4 → ℝ) ∘ π)).2 = 1 := by
      rw [← ofCoords_zero_eq_iff (toCoords_mem hc), ofCoords_toCoords hc]
      simp [ha, hpa]
    have e : cornerPoint T (t, π) ⟨_, toCoords_mem hc⟩ = T.homeo (Quot.mk _ ⟨t, p⟩) := by
      refine homeo_mk_congr rfl ?_
      funext i
      show ofCoords (toCoords _) (π.symm i) = _
      rw [ofCoords_toCoords hc]
      simp
    rw [← e, weightMap_cornerPoint] at hv
    simp only [chart] at hv
    split_ifs at hv with hvx
    · have htop : v.1.2 = true := by
        by_contra hb
        obtain ⟨h0, h1, -, hsw, -⟩ := weight_spec (toCoords_mem hc)
        rw [hs, sOf] at hsw
        have h2 : ∑ l : Label, (if l.2 then 0 else weight (toCoords ((p : Fin 4 → ℝ) ∘ π)) l) =
            0 := by
          have h3 := Finset.sum_add_distrib (s := (Finset.univ : Finset Label))
            (f := fun l => if l.2 then weight (toCoords ((p : Fin 4 → ℝ) ∘ π)) l else 0)
            (g := fun l => if l.2 then 0 else weight (toCoords ((p : Fin 4 → ℝ) ∘ π)) l)
          rw [Finset.sum_congr rfl fun l _ => show _ = weight (toCoords ((p : Fin 4 → ℝ) ∘ π)) l by
            split_ifs <;> simp, h1, hsw] at h3
          linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => by split_ifs <;> simp [h0]] at h2
        exact hv (by simpa [hb] using h2 v.1 (Finset.mem_univ _))
      rw [← hvx, topCusp_vertexOf, if_pos htop, cuspOf, ha, hh]
    · exact absurd rfl hv
  · intro hy
    obtain ⟨x, c, rfl⟩ := exists_cornerPoint T hI y
    simp only [weightMap_cornerPoint] at hy
    obtain ⟨-, h1, -, hs, -⟩ := weight_spec c.2
    have htop : ∀ l, weight c.1 l ≠ 0 → l.2 = true ∧ cuspOf T x = h := fun l hl => by
      have := hy (vertexOf T l x) (by rwa [chart_vertexOf])
      rw [topCusp_vertexOf] at this
      split_ifs at this with hb
      exact ⟨hb, Option.some.inj this⟩
    have hs1 : c.1.2 = 1 := by
      rw [← hs, ← h1, sOf]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : weight c.1 l = 0
      · simp [hl]
      · simp [(htop l hl).1]
    obtain ⟨l, hl, -⟩ := exists_greatest c.2
    refine ⟨x.1, ⟨ofCoords c.1 ∘ x.2.symm, ofCoords_comp_mem x.2 c.2 _⟩, x.2 0, hI _ _,
      (htop l hl).2, ?_, rfl⟩
    show ofCoords c.1 (x.2.symm (x.2 0)) = _
    rw [symm_apply_apply]
    exact (ofCoords_zero_eq_iff c.2).2 hs1

/-- A closed simplex lies in a cusp torus when all its vertices do. -/
theorem carrier_subset_cuspTorus_iff (h : T.Cusp)
    (s : Finset (Fin (T.cuspedTriangulation hI).numVertices)) :
    (T.cuspedTriangulation hI).carrier s ⊆ T.cuspTorus h ↔
      ∀ v, numbering T v ∈ s → topCusp T v = some h := by
  classical
  constructor
  · intro hs v hv
    have hmem : (T.cuspedTriangulation hI).vertex (numbering T v) ∈
        (T.cuspedTriangulation hI).carrier s := (mem_carrier_iff T hI).2 fun w hw => by
      rw [weightMap_vertex] at hw
      split_ifs at hw with e
      · rwa [e]
      · exact absurd rfl hw
    exact (mem_cuspTorus_iff T hI h _).1 (hs hmem) v (by simp [weightMap_vertex])
  · intro hv y hy
    exact (mem_cuspTorus_iff T hI h y).2 fun v hv' => hv v ((mem_carrier_iff T hI).1 hy v hv')

/-- **Each cusp torus is a subcomplex.** -/
theorem exists_face_of_mem_cuspTorus (h : T.Cusp) {y : M} (hy : y ∈ T.cuspTorus h) :
    ∃ s ∈ (T.cuspedTriangulation hI).faces,
      (T.cuspedTriangulation hI).carrier s ⊆ T.cuspTorus h ∧
        y ∈ (T.cuspedTriangulation hI).carrier s := by
  classical
  obtain ⟨⟨-, h1⟩, x, hx⟩ := weightMap_mem T hI y
  refine ⟨({v | weightMap T hI y v ≠ 0} : Finset (SubVertex T)).map (numbering T).toEmbedding,
    ⟨?_, x, fun i hi => ?_⟩, ?_, ?_⟩
  · refine Finset.Nonempty.map ?_
    rw [Finset.filter_nonempty_iff]
    by_contra hne
    push Not at hne
    rw [Finset.sum_eq_zero fun v hv => hne v hv] at h1
    exact zero_ne_one h1
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hi
    simp only [Equiv.toEmbedding_apply, symm_apply_apply, Finset.mem_filter] at hv ⊢
    refine ⟨?_, fun j hj => ?_⟩
    · obtain ⟨l, q⟩ := v
      exact (hx _ hv.2).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hj
      simpa using (hx _ hv.2).2 w (Finset.mem_filter.1 hw).2
  · rw [carrier_subset_cuspTorus_iff]
    intro v hv
    obtain ⟨w, hw, e⟩ := Finset.mem_map.1 hv
    obtain rfl := (numbering T).injective e
    exact (mem_cuspTorus_iff T hI h y).1 hy w (Finset.mem_filter.1 hw).2
  · exact (mem_carrier_iff T hI).2 fun v hv =>
      Finset.mem_map.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- The vertices of the triangle of a flag and an order, by growing label. -/
def triangleVertex (p : Flag T × Perm (Fin 3)) (j : Fin 3) :
    Fin (Fintype.card (SubVertex T)) :=
  numbering T (vertexOf T (prefixSet p.2 j, true) p.1)

theorem triangleVertex_strictMono (p : Flag T × Perm (Fin 3)) :
    StrictMono (triangleVertex T p) := fun i j hij =>
  numbering_lt T ((by decide +kernel : ∀ (σ : Perm (Fin 3)) (i j : Fin 3), i < j →
    rank (prefixSet σ i, true) < rank (prefixSet σ j, true)) p.2 i j hij)

/-- The triangle of a flag and an order. -/
def triangle (p : Flag T × Perm (Fin 3)) : Finset (Fin (Fintype.card (SubVertex T))) :=
  Finset.univ.map ⟨triangleVertex T p, (triangleVertex_strictMono T p).injective⟩

theorem mem_triangle {p : Flag T × Perm (Fin 3)} {i : Fin (Fintype.card (SubVertex T))} :
    i ∈ triangle T p ↔ ∃ j, triangleVertex T p j = i := by
  simp [triangle]

theorem triangle_mem (p : Flag T × Perm (Fin 3)) :
    triangle T p ∈ (T.cuspedTriangulation hI).complex.faces ∧ (triangle T p).card = 2 + 1 := by
  refine ⟨⟨by simp [triangle], p.1, fun i hi => ?_⟩, by simp [triangle]⟩
  obtain ⟨j, rfl⟩ := (mem_triangle T).1 hi
  have key : ∀ (w : SubVertex T) {l : Label} {x : Flag T}, w = vertexOf T l x →
      w = vertexOf T w.1 x := by
    rintro _ l x rfl
    rfl
  refine ⟨key _ (symm_apply_apply _ _), fun i' hi' => ?_⟩
  obtain ⟨j', rfl⟩ := (mem_triangle T).1 hi'
  simp only [triangleVertex, symm_apply_apply]
  exact comparable_prefixSet j j' true true (fun _ h => Bool.noConfusion h)
    fun _ h => Bool.noConfusion h

/-- A flag with an order is known by its triangle. -/
theorem triangle_injective : Function.Injective (triangle T) := by
  intro p p' h
  have hv : ∀ j, triangleVertex T p' j = triangleVertex T p j := fun j => by
    have e1 : (Finset.univ.map ⟨triangleVertex T p, (triangleVertex_strictMono T p).injective⟩) =
      triangle T p' := h
    have := Finset.orderEmbOfFin_unique (s := triangle T p') (k := 3) (by simp [triangle])
      (f := triangleVertex T p) (fun i => e1 ▸ by simp) (triangleVertex_strictMono T p)
    have := Finset.orderEmbOfFin_unique (s := triangle T p') (k := 3) (by simp [triangle])
      (f := triangleVertex T p') (fun i => (mem_triangle T).2 ⟨i, rfl⟩)
      (triangleVertex_strictMono T p')
    simp_all
  have hl : ∀ j, vertexOf T (prefixSet p'.2 j, true) p'.1 = vertexOf T (prefixSet p.2 j,
      true) p.1 :=
    fun j => (numbering T).injective (hv j)
  have hσ : p'.2 = p.2 := (by decide +kernel : ∀ σ σ' : Perm (Fin 3),
    (∀ j, prefixSet σ j = prefixSet σ' j) → σ = σ') _ _
      fun j => congrArg (fun v : SubVertex T => v.1.1) (hl j)
  refine Prod.ext ?_ hσ.symm
  have h2 := hl 2
  rw [hσ, (perm_cases p.2).2] at h2
  have hq := Quot.eqvGen_exact (eq_of_heq (Sigma.mk.inj h2).2)
  have key : ∀ y z, Relation.EqvGen
      (fun y z : Flag T => ∃ a, Avoids a ((6, true) : Label) ∧ flagStep T a y = z) y z → y = z := by
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      obtain ⟨a, ha, -⟩ := hyz
      revert ha
      refine Fin.cases ?_ (fun k => ?_) a
      · intro (ha : true = false)
        exact Bool.noConfusion ha
      · intro (ha : mem 6 k = false)
        exact absurd ha ((by decide : ∀ k, mem 6 k ≠ false) k)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ hq).symm

/-- Every triangle in a cusp torus is the triangle of a flag there and an order. -/
theorem exists_triangle_eq (h : T.Cusp) (s : (T.cuspedTriangulation hI).Simplex 2)
    (hs : (T.cuspedTriangulation hI).carrier s.1 ⊆ T.cuspTorus h) :
    ∃ p, triangle T p = s.1 ∧ cuspOf T p.1 = h := by
  classical
  rw [carrier_subset_cuspTorus_iff] at hs
  obtain ⟨s, ⟨hne, x, hx⟩, hcard⟩ := s
  have hcusp : ∀ i ∈ s, ((numbering T).symm i).1.2 = true ∧ cuspOf T x = h := fun i hi => by
    have := hs ((numbering T).symm i) ((apply_symm_apply (numbering T) i).symm ▸ hi)
    rw [(hx i hi).1, topCusp_vertexOf] at this
    split_ifs at this with hb
    exact ⟨hb, Option.some.inj this⟩
  obtain ⟨σ, hσ⟩ := exists_order (s.image fun i => ((numbering T).symm i).1.1) (by
    simp only [Finset.mem_image]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
    exact ((hx i hi).2 i' hi').imp And.left And.left)
  obtain ⟨i, hi⟩ := hne
  refine ⟨(x, σ), (Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm, (hcusp i hi).2⟩
  · obtain ⟨j, hj⟩ := hσ _ (Finset.mem_image_of_mem _ hi)
    refine (mem_triangle T).2 ⟨j, ?_⟩
    have hl : ((numbering T).symm i).1 = (prefixSet σ j, true) := Prod.ext hj (hcusp i hi).1
    rw [triangleVertex, ← hl, ← (hx i hi).1, apply_symm_apply]
  · rw [(triangle_mem T hI (x, σ)).2]
    exact hcard.ge

/-- The sign of a flag and an order. -/
def flagSign (p : Flag T × Perm (Fin 3)) : ℤ :=
  (Perm.sign p.1.2 : ℤ) * (Perm.sign p.2 : ℤ)

open Classical in
/-- The signs of the triangles in the cusp torus at `h`. -/
def cuspSigning (h : T.Cusp) (s : (T.cuspedTriangulation hI).Simplex 2) : ℤ :=
  ∑ p, if triangle T p = s.1 ∧ cuspOf T p.1 = h then flagSign T p else 0

/-- The signs are those of a signing of the triangles of the torus. -/
theorem isTriangleSigning_cuspSigning (h : T.Cusp) :
    (T.cuspedTriangulation hI).IsTriangleSigning (T.cuspTorus h) (cuspSigning T hI h) := by
  classical
  refine fun s => ⟨fun hs => ?_, fun hs => Finset.sum_eq_zero fun p _ => if_neg fun hp => hs ?_⟩
  · obtain ⟨p, hp, hph⟩ := exists_triangle_eq T hI h s hs
    rw [cuspSigning, Finset.sum_eq_single p (fun q _ hq => if_neg fun hq' =>
      hq (triangle_injective T (hq'.1.trans hp.symm))) (by simp), if_pos ⟨hp, hph⟩, flagSign]
    rcases Int.units_eq_one_or (Perm.sign p.1.2) with e | e <;>
      rcases Int.units_eq_one_or (Perm.sign p.2) with e' | e' <;> simp [e, e']
  · rw [carrier_subset_cuspTorus_iff]
    intro v hv
    rw [← hp.1] at hv
    obtain ⟨j, hj⟩ := (mem_triangle T).1 hv
    rw [← (numbering T).injective hj, topCusp_vertexOf, if_pos rfl, hp.2]

/-- The neighbour of a flag and an order across the `j`-th side of their triangle. -/
def across (j : Fin 3) (p : Flag T × Perm (Fin 3)) : Flag T × Perm (Fin 3) :=
  if j = 2 then (flagStep T (p.2 2).succ p.1, p.2) else (p.1, p.2 * swap j (j + 1))

theorem across_across (j : Fin 3) (p : Flag T × Perm (Fin 3)) :
    across T j (across T j p) = p := by
  by_cases hj : j = 2
  · simp [across, hj, flagStep_flagStep]
  · simp [across, hj, mul_assoc]

theorem triangleVertex_across {j i : Fin 3} (hij : i ≠ j) (p : Flag T × Perm (Fin 3)) :
    triangleVertex T (across T j p) i = triangleVertex T p i := by
  by_cases hj : j = 2
  · subst hj
    simp only [across, if_pos, triangleVertex]
    rw [vertexOf_flagStep T (show Avoids (p.2 2).succ (prefixSet p.2 i, true) from
      (by decide +kernel : ∀ (σ : Perm (Fin 3)) (i : Fin 3), i ≠ 2 →
        mem (prefixSet σ i) (σ 2) = false) p.2 i hij)]
  · simp only [across, hj, if_false, triangleVertex]
    rw [(by decide +kernel : ∀ (σ : Perm (Fin 3)) (i j : Fin 3), i ≠ j → j ≠ 2 →
      prefixSet (σ * swap j (j + 1)) i = prefixSet σ i) p.2 i j hij hj]

theorem flagSign_across (hodd : T.IsOrientedIdeal) (j : Fin 3) (p : Flag T × Perm (Fin 3)) :
    flagSign T (across T j p) = -flagSign T p := by
  by_cases hj : j = 2
  · simp only [across, hj, if_pos, flagSign, flagStep]
    split_ifs
    · simp [hodd.sign_gluingPerm]
    · rw [Perm.sign_mul, Perm.sign_swap ((by decide : ∀ a : Fin 4, a ≠ a + 1) _)]
      simp
  · simp only [across, hj, if_false, flagSign]
    rw [Perm.sign_mul, Perm.sign_swap ((by decide : ∀ a : Fin 3, a ≠ a + 1) _)]
    simp

theorem cuspOf_across (j : Fin 3) (p : Flag T × Perm (Fin 3)) :
    cuspOf T (across T j p).1 = cuspOf T p.1 := by
  by_cases hj : j = 2
  · simp [across, hj, cuspOf_flagStep T (Fin.succ_ne_zero _)]
  · simp [across, hj]

open Classical in
/-- **The signed triangles of a cusp torus are a cycle.** -/
theorem sum_cuspSigning_incidence_eq_zero (hodd : T.IsOrientedIdeal) (h : T.Cusp)
    (e : Finset (Fin (T.cuspedTriangulation hI).numVertices)) :
    ∑ s : (T.cuspedTriangulation hI).Simplex 2, ∑ v ∈ s.1,
      (if s.1.erase v = e then cuspSigning T hI h s * (-1) ^ (s.1.filter (· < v)).card else 0) =
      0 := by
  let term : Flag T × Perm (Fin 3) → Fin 3 → ℤ := fun p j =>
    if cuspOf T p.1 = h ∧ (triangle T p).erase (triangleVertex T p j) = e then
      flagSign T p * (-1) ^ (j : ℕ) else 0
  have h1 : ∀ s : (T.cuspedTriangulation hI).Simplex 2, (∑ v ∈ s.1,
      if s.1.erase v = e then cuspSigning T hI h s * (-1) ^ (s.1.filter (· < v)).card else 0) =
      ∑ p, if triangle T p = s.1 then ∑ j, term p j else 0 := by
    intro s
    simp only [cuspSigning, Finset.sum_mul, ite_zero_mul]
    rw [Finset.sum_congr rfl fun v _ => show _ = ∑ p, if triangle T p = s.1 then
        (if cuspOf T p.1 = h ∧ (triangle T p).erase v = e then
          flagSign T p * (-1) ^ ((triangle T p).filter (· < v)).card else 0) else 0 from ?_,
      Finset.sum_comm]
    · refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rw [← hp, triangle, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcount : ((triangle T p).filter (· < triangleVertex T p j)).card = (j : ℕ) := by
          rw [triangle, Finset.filter_map, Finset.card_map,
            show Finset.univ.filter ((· < triangleVertex T p j) ∘
              (⟨triangleVertex T p, (triangleVertex_strictMono T p).injective⟩ : _ ↪ _)) =
                Finset.Iio j by ext; simp [(triangleVertex_strictMono T p).lt_iff_lt],
            Fin.card_Iio]
        simp only [term, triangle] at hcount ⊢
        simp only [Function.Embedding.coeFn_mk] at hcount ⊢
        rw [hcount]
        exact if_congr Iff.rfl rfl rfl
      · exact Finset.sum_const_zero
    · split_ifs with hs
      · refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : triangle T p = s.1
        · simp only [hp, true_and, hs, if_true, and_true]
          exact if_congr Iff.rfl rfl rfl
        · simp [hp]
      · refine (Finset.sum_eq_zero fun p _ => ?_).symm
        by_cases hp : triangle T p = s.1
        · simp [hp, hs]
        · simp [hp]
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_comm]
  have h2 : ∀ p, (∑ s : (T.cuspedTriangulation hI).Simplex 2,
      if triangle T p = s.1 then ∑ j, term p j else 0) = ∑ j, term p j := fun p => by
    refine (Finset.sum_eq_single_of_mem ⟨triangle T p, triangle_mem T hI p⟩ (Finset.mem_univ _)
      fun s _ hs => ?_).trans (if_pos rfl)
    exact if_neg fun he => hs (Subtype.ext he.symm)
  rw [Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hneg : ∀ p, term (across T j p) j = -term p j := fun p => by
    have he : (triangle T (across T j p)).erase (triangleVertex T (across T j p) j) =
        (triangle T p).erase (triangleVertex T p j) := by
      ext i
      simp only [Finset.mem_erase, mem_triangle]
      constructor <;> rintro ⟨hne, k, rfl⟩
      · have hk : k ≠ j := fun e => hne (e ▸ rfl)
        rw [triangleVertex_across T hk]
        exact ⟨fun e => hk ((triangleVertex_strictMono T p).injective e), k, rfl⟩
      · have hk : k ≠ j := fun e => hne (e ▸ rfl)
        rw [← triangleVertex_across T hk]
        exact ⟨fun e => hk ((triangleVertex_strictMono T _).injective e), k, rfl⟩
    simp only [term, he, cuspOf_across, flagSign_across T hodd]
    split_ifs <;> simp
  have hs : ∑ p, term p j = -∑ p, term p j := by
    conv_lhs => rw [← Equiv.sum_comp
      (⟨across T j, across T j, across_across T j, across_across T j⟩ : Equiv.Perm _)
        fun p => term p j]
    simp [hneg]
  linarith

end TuraevViro.GluedTetrahedra.CuspedTriangulation
