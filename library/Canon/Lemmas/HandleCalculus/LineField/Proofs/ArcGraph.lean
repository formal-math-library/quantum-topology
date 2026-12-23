/-
Connected graphs with at most two edges at each point.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellDouble
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks

/-!
# Graphs that are arcs or circles

A connected graph of edges of a complex with at most two edges at each point is an arc or a
circle, so a finite complex whose space is carried onto it by a piecewise-affine bijection is a
combinatorial 1-sphere or 1-ball.

## Main results

* `HandleCalculus.LineField.isPLCell_zero_or_plSphere`: the graph is an arc or a circle.
* `HandleCalculus.LineField.isCombinatorialSphere_or_ball_of_graph`: complexes over it.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Canon.TriangleSurface Relation

namespace HandleCalculus.LineField

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : SimplicialComplex ℝ E}
  {Z : Finset (Finset E)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- Links between points are reversed. -/
theorem edgeLinked_symm {a b : E} (h : ReflTransGen (EdgeLinked Z) a b) :
    ReflTransGen (EdgeLinked Z) b a :=
  ReflTransGen.mono (fun _ _ ⟨e, he, hx, hy⟩ ↦ ⟨e, he, hy, hx⟩) _ _ h.swap

/-- A connected graph with at most two edges at each point is an arc, or else it is a circle. -/
theorem isPLCell_zero_or_plSphere [FiniteDimensional ℝ E] (hZ : ∀ e ∈ Z, e ∈ K.faces ∧ e.card = 2)
    (hne : Z.Nonempty) (hdeg : ∀ w, (Z.filter (w ∈ ·)).card ≤ 2)
    (hconn : ∀ e ∈ Z, ∀ e' ∈ Z, ∀ w ∈ e, ∀ w' ∈ e', ReflTransGen (EdgeLinked Z) w w') :
    (∃ R, IsPLCell 0 (⋃ e ∈ Z, convexHull ℝ (e : Set E)) R) ∨
      ∃ φ, IsPiecewiseAffineBijOn φ (plSphere 1) (⋃ e ∈ Z, convexHull ℝ (e : Set E)) := by
  classical
  by_cases hend : ∃ a, (Z.filter (a ∈ ·)).card = 1
  · obtain ⟨a, ha⟩ := hend
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < (Z.filter (a ∈ ·)).card by omega)
    obtain ⟨hdZ, had⟩ := Finset.mem_filter.1 hd
    exact .inl ⟨_, isPLCell_of_path hZ hdeg ha fun e he w hw ↦ hconn d hdZ e he a had w hw⟩
  push Not at hend
  have htwo : ∀ e ∈ Z, ∀ w ∈ e, (Z.filter (w ∈ ·)).card = 2 := fun e he w hw ↦ by
    have := hdeg w
    have := hend w
    have := Finset.card_pos.2 ⟨e, (Finset.mem_filter (p := (w ∈ ·))).2 ⟨he, hw⟩⟩
    omega
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hZ e₀ he₀).2
  set Z' := Z.erase {a, b}
  have hfil : ∀ w, Z'.filter (w ∈ ·) = (Z.filter (w ∈ ·)).erase {a, b} := fun w ↦
    Finset.filter_erase _ _ _
  -- the part of the rest that is linked to `a`
  set Za := Z'.filter fun e ↦ ∀ w ∈ e, ReflTransGen (EdgeLinked Z') a w
  have hsat : ∀ w, ReflTransGen (EdgeLinked Z') a w → ∀ e ∈ Z', w ∈ e → e ∈ Za :=
    fun w hw e he hwe ↦
      Finset.mem_filter.2 ⟨he, fun x hx ↦ hw.tail ⟨e, he, hwe, hx⟩⟩
  have hlink : ∀ w, ReflTransGen (EdgeLinked Z') a w → ReflTransGen (EdgeLinked Za) a w := by
    intro w hw
    induction hw with
    | refl => exact .refl
    | @tail p q hp hpq ih =>
      obtain ⟨e, he, hpe, hqe⟩ := hpq
      exact ih.tail ⟨e, hsat p hp e he hpe, hpe, hqe⟩
  have hdega : ∀ w, ReflTransGen (EdgeLinked Z') a w →
      Za.filter (w ∈ ·) = Z'.filter (w ∈ ·) := fun w hw ↦ by
    ext e
    simp only [Za, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨Finset.mem_filter.1 (hsat w hw e h.1 h.2), h.2⟩⟩
  have hone : (Z'.filter (a ∈ ·)).card = 1 := by
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨he₀, by simp⟩),
      htwo _ he₀ a (by simp)]
  have ha : (Za.filter (a ∈ ·)).card = 1 := by rw [hdega a .refl, hone]
  have hcell := isPLCell_of_path (Z := Za)
    (fun e he ↦ hZ e (Finset.mem_of_mem_erase (Finset.mem_filter.1 he).1))
    (fun w ↦ (Finset.card_le_card (Finset.filter_subset_filter _
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))).trans (hdeg w))
    ha fun e he w hw ↦ hlink w ((Finset.mem_filter.1 he).2 w hw)
  -- the only other possible end is `b`
  have hends : {w | (Za.filter (w ∈ ·)).card = 1} ⊆ ({a, b} : Set E) := fun w hw ↦ by
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (Za.filter (w ∈ ·)).card by
      rw [show (Za.filter (w ∈ ·)).card = 1 from hw]; exact one_pos)
    obtain ⟨heZa, hwe⟩ := Finset.mem_filter.1 he
    obtain ⟨heZ', hea⟩ := Finset.mem_filter.1 heZa
    have h1 : (Z'.filter (w ∈ ·)).card = 1 := hdega w (hea w hwe) ▸ hw
    by_contra hwab
    rw [hfil, Finset.erase_eq_of_notMem (fun h ↦ hwab (by simpa using (Finset.mem_filter.1 h).2)),
      htwo e (Finset.mem_of_mem_erase heZ') w hwe] at h1
    omega
  have hrim : {w | (Za.filter (w ∈ ·)).card = 1} = ({a, b} : Set E) := by
    obtain ⟨j, hj, hR⟩ := hcell
    rw [plSphere_zero, image_pair] at hR
    have hne' : j (fun _ ↦ -1) ≠ j (fun _ ↦ 1) := fun h ↦ by
      have := congrFun (hj.bijOn.injOn (fun i ↦ by simp) (fun i ↦ by simp) h) 0
      norm_num at this
    rw [← hR] at hends ⊢
    refine Set.eq_of_subset_of_ncard_le hends ?_ (toFinite _)
    rw [ncard_pair hab, ncard_pair hne']
  have hball : ReflTransGen (EdgeLinked Z') a b := by
    have hb : (Za.filter (b ∈ ·)).card = 1 := hrim.ge (mem_insert_of_mem _ rfl)
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (Za.filter (b ∈ ·)).card by omega)
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2 b (Finset.mem_filter.1 he).2
  -- everything is linked to `a` in the rest
  have hall : ∀ w, ReflTransGen (EdgeLinked Z) a w → ReflTransGen (EdgeLinked Z') a w := by
    intro w hw
    induction hw with
    | refl => exact .refl
    | @tail p q _ hpq ih =>
      obtain ⟨e, he, hpe, hqe⟩ := hpq
      by_cases hne' : e = {a, b}
      · subst hne'
        rcases Finset.mem_insert.1 hqe with rfl | h
        exacts [.refl, Finset.mem_singleton.1 h ▸ hball]
      · exact ih.tail ⟨e, Finset.mem_erase.2 ⟨hne', he⟩, hpe, hqe⟩
  have hZa : Za = Z' := Finset.filter_true_of_mem fun e he w hw ↦
    hall w (hconn _ he₀ e (Finset.mem_of_mem_erase he) a (by simp) w hw)
  rw [hZa] at hcell
  rw [hZa] at hrim
  rw [hrim] at hcell
  obtain ⟨φ, hφ⟩ := hcell.exists_bijOn_plSphere_union (isPLCell_segment hab) (fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx.1
    have hxab : x ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair]
      exact hx.2
    obtain ⟨hne', heZ⟩ := Finset.mem_erase.1 he
    have hxi := K.inter_subset_convexHull (hZ e heZ).1 (hZ _ he₀).1 ⟨hxe, hxab⟩
    rcases ((e : Set E) ∩ ↑({a, b} : Finset E)).eq_empty_or_nonempty with h | ⟨z, hze, hz⟩
    · rw [h, convexHull_empty] at hxi
      exact absurd hxi (notMem_empty x)
    have hsingle : (e : Set E) ∩ ↑({a, b} : Finset E) = {z} := by
      refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ⟨hze, hz⟩)
      by_contra hyz
      refine hne' (Finset.eq_of_subset_of_card_le (s := {y, z}) (t := e) ?_ ?_ ▸ ?_)
      · exact Finset.insert_subset hy.1 (Finset.singleton_subset_iff.2 hze)
      · rw [(hZ e heZ).2, Finset.card_pair hyz]
      · refine Finset.eq_of_subset_of_card_le ?_ ?_
        · exact Finset.insert_subset hy.2 (Finset.singleton_subset_iff.2 hz)
        · rw [(hZ _ he₀).2, Finset.card_pair hyz]
    rw [hsingle, convexHull_singleton] at hxi
    rw [hxi]
    simpa using hz)
  refine .inr ⟨φ, ?_⟩
  have hseg : convexHull ℝ (({a, b} : Finset E) : Set E) = segment ℝ a b := by
    rw [Finset.coe_pair, convexHull_pair]
  rwa [← hseg, union_comm, ← Finset.set_biUnion_insert _ _ fun e : Finset E ↦ convexHull ℝ (e : Set E),
    Finset.insert_erase he₀] at hφ

omit [DecidableEq E] in
/-- Over an arc or a circle a complex is a 1-ball or a 1-sphere. -/
theorem isCombinatorialSphere_or_ball_of_plCell [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {T : SimplicialComplex ℝ F} (hT : T.faces.Finite) {f : F → E} {A : Set E}
    (hf : IsPiecewiseAffineBijOn f T.space A)
    (h : (∃ R, IsPLCell 0 A R) ∨ ∃ φ, IsPiecewiseAffineBijOn φ (plSphere 1) A) :
    T.IsCombinatorialSphere 1 ∨ T.IsCombinatorialBall 1 := by
  classical
  rcases h with ⟨R, j, hj, -⟩ | ⟨φ, hφ⟩
  · let s : Finset (Fin 1 → ℝ) := {fun _ ↦ -1, fun _ ↦ 1}
    have hne : (fun _ ↦ (-1 : ℝ)) ≠ fun _ : Fin 1 ↦ (1 : ℝ) := fun h ↦ by
      have := congrFun h 0
      norm_num at this
    have hs : AffineIndependent ℝ ((↑) : s → Fin 1 → ℝ) := by
      have := (affineIndependent_of_ne ℝ hne).range
      rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
        singleton_union, ← Finset.coe_pair] at this
    have hspace : (faceComplex s hs).space = plBall 1 := by
      rw [space_faceComplex, Finset.coe_pair, convexHull_pair]
      have hconv : Convex ℝ (plBall 1) := fun x hx y hy a c ha hc hac i ↦ by
        have h1 := abs_le.1 (hx i)
        have h2 := abs_le.1 (hy i)
        refine abs_le.2 ⟨?_, ?_⟩ <;>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith
      refine Subset.antisymm (hconv.segment_subset (fun i ↦ by simp) fun i ↦ by simp)
        fun x hx ↦ ?_
      have := abs_le.1 (hx 0)
      refine ⟨(1 - x 0) / 2, (1 + x 0) / 2, by linarith, by linarith, by ring, funext fun i ↦ ?_⟩
      rw [Fin.fin_one_eq_zero i]
      simp
      ring
    obtain ⟨k, hk, -⟩ := exists_symm_space finite_faceComplex (hspace.symm ▸ hj)
    exact .inr (isCombinatorialBall_of_bijOn hT finite_faceComplex (hk.comp hf)
      (isCombinatorialBall_faceComplex hs (Finset.card_pair hne)))
  · obtain ⟨q, hq⟩ := exists_bijOn_sphereModel 1
    obtain ⟨k, hk, -⟩ := exists_symm_space finite_properFaceComplex
      ((plSphere_eq_sphere 1 ▸ hφ).comp hq)
    exact .inl ((isCombinatorialSphere_iff hT).2 ⟨_, hk.comp hf⟩)

/-- A finite complex over a connected graph with at most two edges at each point is a 1-sphere
or a 1-ball. -/
theorem isCombinatorialSphere_or_ball_of_graph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {T : SimplicialComplex ℝ F} (hT : T.faces.Finite) {f : F → E}
    (hf : IsPiecewiseAffineBijOn f T.space (⋃ e ∈ Z, convexHull ℝ (e : Set E)))
    (hZ : ∀ e ∈ Z, e ∈ K.faces ∧ e.card = 2)
    (hne : Z.Nonempty) (hdeg : ∀ w, (Z.filter (w ∈ ·)).card ≤ 2)
    (hconn : ∀ e ∈ Z, ∀ e' ∈ Z, ∀ w ∈ e, ∀ w' ∈ e', ReflTransGen (EdgeLinked Z) w w') :
    T.IsCombinatorialSphere 1 ∨ T.IsCombinatorialBall 1 :=
  isCombinatorialSphere_or_ball_of_plCell hT hf (isPLCell_zero_or_plSphere hZ hne hdeg hconn)

end HandleCalculus.LineField

end
