/-
The groups of planar unlinks.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Counts
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Spanning

/-!
# The groups of planar unlinks

A curve in the plane has groups on which its marked points act.  All circles are born, points act,
and all circles die: the number vanishes if a circle has no point or several ones, and it is a sign
if each circle has one point.

## Main results

* `FurtherProofs.SingularCube.PlaneGroups.IsGenerator.isPlanarCount`: **the numbers**.
-/

open Set Function Jordan

namespace FurtherProofs.SingularCube.PlaneGroups

variable {o : ℂ → ℝ} {X : Type*} {V S : X → Set ℂ} {T : PlaneGroups o V S} {Z C : Set ℂ}

section

variable {b : T.Group Z →+ T.Group (Z ∪ C)} {d : T.Group (Z ∪ C) →+ T.Group Z}
  {P : Set X} (hC : IsJordanCurve C) (hCZ : Disjoint (cell C) Z) (hb : T.IsMap Z (Z ∪ C) b)
  (hd : T.IsMap (Z ∪ C) Z d) (hP : AreMarked (fun x : P => V x) (fun x => S x) (Z ∪ C)) {x y : X}
  (hx : x ∈ P) (hy : y ∈ P) (hyC : S y ⊆ C)
include hC hCZ hb hd hP hx hy hyC

variable (hP' : AreMarked (fun x : {x ∈ P | ¬S x ⊆ C} => V x) (fun x => S x) Z)
include hP'

/-- A point of the circle and one of another circle. -/
private theorem point_comm_of_subset (hxC : ¬S x ⊆ C) (z) :
    T.point x (Z ∪ C) (T.point y _ z) = T.point y _ (T.point x _ z) := by
  have hxV := hP.inter_eq ⟨x, hx⟩
  have hxZ : Z ∩ V x = S x := hP'.inter_eq ⟨x, hx, hxC⟩
  obtain ⟨s, h4⟩ := T.exists_death_point_birth hC hCZ hb hd hyC (hP.inter_eq ⟨y, hy⟩)
  obtain ⟨t, ht⟩ := T.exists_point_comm x y (Z ∪ C)
  have h0 := point_point_of_subset hC hCZ hb hP hy hyC hy hyC
  simp only [Units.smul_def] at h4 ht
  have h5 (α) : T.point x (Z ∪ C) (T.point y _ (b α)) = T.point y _ (T.point x _ (b α)) := by
    refine sub_eq_zero.1 (eq_zero_of_death hC hCZ hb hd hP hy hyC ?_ ?_)
    · rw [map_sub, T.map_point hd hxV hxZ, h4, ← T.map_point hb hxZ hxV, h4, map_zsmul, sub_self]
    · rw [ht, map_sub, map_zsmul, h0, smul_zero, sub_zero, map_zero]
  obtain ⟨α, β, rfl⟩ := exists_eq_birth_add hC hCZ hb hP hy hyC z
  rw [map_add, map_add, map_add, map_add, h5, h0, map_zero, ht, map_zsmul, h0, smul_zero]

omit hx hy hyC in
/-- **The points commute**, if they commute without the circle. -/
private theorem point_comm (ih : ∀ x ∈ {x ∈ P | ¬S x ⊆ C}, ∀ y ∈ {x ∈ P | ¬S x ⊆ C}, ∀ a,
    T.point x Z (T.point y _ a) = T.point y _ (T.point x _ a)) (hC' : IsCircleOf (Z ∪ C) C)
    (hx : x ∈ P) (hy : y ∈ P) (z) :
    T.point x (Z ∪ C) (T.point y _ z) = T.point y _ (T.point x _ z) := by
  by_cases hxC : S x ⊆ C
  · by_cases hyC : S y ⊆ C
    · rw [point_point_of_subset hC hCZ hb hP hx hxC hy hyC,
        point_point_of_subset hC hCZ hb hP hy hyC hx hxC]
    · exact (point_comm_of_subset hC hCZ hb hd hP hy hx hxC hP' hyC z).symm
  by_cases hyC : S y ⊆ C
  · exact point_comm_of_subset hC hCZ hb hd hP hx hy hyC hP' hxC z
  have hxV := hP.inter_eq ⟨x, hx⟩
  have hyV := hP.inter_eq ⟨y, hy⟩
  have hxZ : Z ∩ V x = S x := hP'.inter_eq ⟨x, hx, hxC⟩
  have hyZ : Z ∩ V y = S y := hP'.inter_eq ⟨y, hy, hyC⟩
  have h1 (α) : T.point x (Z ∪ C) (T.point y _ (b α)) = T.point y _ (T.point x _ (b α)) := by
    rw [← T.map_point hb hyZ hyV, ← T.map_point hb hxZ hxV, ← T.map_point hb hxZ hxV,
      ← T.map_point hb hyZ hyV, ih x ⟨hx, hxC⟩ y ⟨hy, hyC⟩]
  obtain ⟨w, hw⟩ := hP.exists_point hC'
  obtain ⟨α, β, rfl⟩ := exists_eq_birth_add hC hCZ hb hP w.2 hw z
  have h2 {v} (hv : v ∈ P) (hvC : ¬S v ⊆ C) :=
    point_comm_of_subset hC hCZ hb hd hP hv w.2 hw hP' hvC
  rw [map_add, map_add, map_add, map_add, h1, h2 hy hyC, h2 hx hxC, h1, h2 hx hxC, h2 hy hyC]

omit hx hy hyC hP' hd in
/-- Two points of the circle among others. -/
private theorem point_pointsMap_eq_zero (hc : ∀ x ∈ P, ∀ y ∈ P, ∀ a,
    T.point x (Z ∪ C) (T.point y _ a) = T.point y _ (T.point x _ a)) (hx : x ∈ P) (hxC : S x ⊆ C)
    {l : List X} (hl : ∀ y ∈ l, y ∈ P) (hy : y ∈ l) (hyC : S y ⊆ C) (z) :
    T.point x (Z ∪ C) (pointsMap (fun x => T.point x _) l z) = 0 := by
  induction l with
  | nil => cases hy
  | cons w l ih =>
    show T.point x (Z ∪ C) (T.point w _ (pointsMap _ l z)) = 0
    obtain ⟨hw, hl⟩ := List.forall_mem_cons.1 hl
    rcases List.mem_cons.1 hy with rfl | hy
    · exact point_point_of_subset hC hCZ hb hP hx hxC hw hyC _
    · rw [hc x hx w hw, ih hl hy, map_zero]

omit hC hCZ hd hx hy hyC in
/-- Points of the other circles. -/
private theorem pointsMap_birth {l : List X} (hl : ∀ x ∈ l, x ∈ P ∧ ¬S x ⊆ C) (a) :
    pointsMap (fun x => T.point x _) l (b a) = b (pointsMap (fun x => T.point x _) l a) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    obtain ⟨hw, hl⟩ := List.forall_mem_cons.1 hl
    exact (congrArg (T.point w _) (ih hl)).trans
      (T.map_point hb (hP'.inter_eq ⟨w, hw⟩) (hP.inter_eq ⟨w, hw.1⟩) _).symm

omit hx hy hyC in
open scoped Classical in
/-- **A circle is born, points act, and the circle dies.** -/
private theorem death_pointsMap_birth (hc : ∀ x ∈ P, ∀ y ∈ P, ∀ a,
    T.point x (Z ∪ C) (T.point y _ a) = T.point y _ (T.point x _ a)) {l : List X}
    (hl : ∀ x ∈ l, x ∈ P) :
    (l.countP (S · ⊆ C) = 1 → ∃ s : ℤˣ, ∀ a, d (pointsMap (fun x => T.point x _) l (b a)) =
      s • pointsMap (fun x => T.point x _) (l.filter (¬S · ⊆ C)) a) ∧
    (l.countP (S · ⊆ C) ≠ 1 → ∀ a, d (pointsMap (fun x => T.point x _) l (b a)) = 0) := by
  induction l with
  | nil => exact ⟨fun h => by simp at h, fun _ => death_birth_eq_zero hC hCZ hb hd hP⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨h4, h5⟩ := ih hl
    have hxV := hP.inter_eq ⟨x, hx⟩
    by_cases hxC : S x ⊆ C
    · have h6 : (x :: l).filter (¬S · ⊆ C) = l.filter (¬S · ⊆ C) := by simp [hxC]
      have h7 : (x :: l).countP (S · ⊆ C) = l.countP (S · ⊆ C) + 1 := by simp [hxC]
      rw [h6, h7]
      by_cases h8 : l.countP (S · ⊆ C) = 0
      · have h9 : ∀ y ∈ l, ¬S y ⊆ C := by simpa using h8
        obtain ⟨s, h10⟩ := T.exists_death_point_birth hC hCZ hb hd hxC hxV
        refine ⟨fun _ => ⟨s, fun a => ?_⟩, fun h => (h (by rw [h8])).elim⟩
        rw [List.filter_eq_self.2 (by simpa using h9), ← h10]
        exact congrArg (fun z => d (T.point x _ z))
          (pointsMap_birth hb hP hP' (fun y hy => ⟨hl y hy, h9 y hy⟩) a)
      · obtain ⟨y, hy, hyC⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h8)
        exact ⟨fun h => (h8 (by simpa using h)).elim, fun _ a => (congrArg d
          (point_pointsMap_eq_zero hC hCZ hb hP hc hx hxC hl hy (by simpa using hyC) _)).trans
            (map_zero d)⟩
    · have h6 : (x :: l).filter (¬S · ⊆ C) = x :: l.filter (¬S · ⊆ C) := by simp [hxC]
      have h7 : (x :: l).countP (S · ⊆ C) = l.countP (S · ⊆ C) := by simp [hxC]
      have h8 := T.map_point hd hxV (hP'.inter_eq ⟨x, hx, hxC⟩)
      rw [h6, h7]
      refine ⟨fun h => ?_, fun h a => (h8 _).trans ?_⟩
      · obtain ⟨s, hs⟩ := h4 h
        refine ⟨s, fun a => (h8 _).trans ((congrArg (T.point x Z) (hs a)).trans ?_)⟩
        rw [Units.smul_def, map_zsmul]
        rfl
      · exact (congrArg (T.point x Z) (h5 h a)).trans (map_zero _)

end

variable {g : ∀ Z, T.Group Z} {δ : ∀ Z, T.Group Z →+ ℤ}

open scoped Classical in
/-- The points of `P` commute, and the numbers of closed planar surfaces are known: all circles of
`Z` are born, points act, and all circles die. -/
private structure HasCounts (T : PlaneGroups o V S) (g : ∀ Z, T.Group Z) (δ : ∀ Z, T.Group Z →+ ℤ)
    (P : Set X) (Z : Set ℂ) : Prop where
  comm (x) (_ : x ∈ P) (y) (_ : y ∈ P) (a) :
    T.point x Z (T.point y _ a) = T.point y _ (T.point x _ a)
  exists_eq (l : List X) : (∀ x ∈ l, x ∈ P) → (∀ C, IsCircleOf Z C → l.countP (S · ⊆ C) = 1) →
    ∃ s : ℤˣ, δ Z (pointsMap (fun x => T.point x _) l (g _)) = s
  eq_zero (l : List X) {C} : (∀ x ∈ l, x ∈ P) → IsCircleOf Z C → l.countP (S · ⊆ C) ≠ 1 →
    δ Z (pointsMap (fun x => T.point x _) l (g _)) = 0

private theorem IsGenerator.hasCounts (hg : T.IsGenerator g δ) {f : ℂ → ℝ} (hf : IsPicture o f)
    {P : Set X} (hP : AreMarked (fun x : P => V x) (fun x => S x) (f ⁻¹' {0})) :
    T.HasCounts g δ P (f ⁻¹' {0}) := by
  classical
  refine hf.induction_on (p := fun Z => ∀ {P : Set X},
    AreMarked (fun x : P => V x) (fun x => S x) Z → T.HasCounts g δ P Z)
    (fun {f} hf h P hP => ?_) (fun {Z C} hC hCZ h ih P hP => ?_) hP
  · have h1 (x) (hx : x ∈ P) : False := by
      obtain ⟨C, hC, -⟩ := hP.exists_circle ⟨x, hx⟩
      exact h C hC
    refine ⟨fun x hx => (h1 x hx).elim, fun l hl _ => ?_, fun _ C _ hC => (h C hC).elim⟩
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => h1 x (hl x hx)
    obtain ⟨s, hs⟩ := hg.isUnit hf h
    exact ⟨s, hs.symm⟩
  · have h1 : (Z ∪ C) \ C = Z := (hCZ.mono_left (subset_cell C)).symm.sup_sdiff_cancel_right
    have hP' := h1 ▸ hP.sdiff hC
    obtain ⟨h2, h7, h8⟩ := ih hP'
    obtain ⟨b, hb⟩ := T.exists_isMap h
    obtain ⟨d, hd⟩ := T.exists_isMap (T.areInOrder hb).reverse
    have hCJ := hC.isJordanCurve
    have h4 (x) (hx : x ∈ P) (y) (hy : y ∈ P) := point_comm hCJ hCZ hb hd hP hP' h2 hC hx hy
    obtain ⟨s, hs⟩ := hg.birth hCJ hCZ hb
    obtain ⟨t, ht⟩ := hg.death hCJ hCZ hd
    have h9 (l) : δ (Z ∪ C) (pointsMap (fun x => T.point x _) l (g _)) =
        s * t * δ Z (d (pointsMap (fun x => T.point x _) l (b (g Z)))) := by
      have h10 : (s * s * (t * t) : ℤ) = 1 := by simp [Int.units_coe_mul_self]
      rw [ht, hs, Units.smul_def, pointsMap_zsmul, map_zsmul, smul_eq_mul]
      linear_combination (-δ (Z ∪ C) (pointsMap (fun x => T.point x _) l (g _))) * h10
    have h10 {l : List X} (hl : ∀ x ∈ l, x ∈ P) {D} (hD : IsCircleOf (Z ∪ C) D) (hne : D ≠ C) :
        (l.filter (¬S · ⊆ C)).countP (S · ⊆ D) = l.countP (S · ⊆ D) := by
      rw [List.countP_filter]
      refine List.countP_congr fun x hx => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_iff_left_iff_imp]
      intro hxD hxC
      obtain ⟨z, hz⟩ := hP.nonempty ⟨x, hl x hx⟩
      exact ((hD.eq_or_disjoint hC).resolve_left hne).le_bot ⟨hxD hz, hxC hz⟩
    have h11 {l : List X} (hl : ∀ x ∈ l, x ∈ P) (x) (hx : x ∈ l.filter (¬S · ⊆ C)) :
        x ∈ {x ∈ P | ¬S x ⊆ C} := by
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact ⟨hl x hx.1, hx.2⟩
    refine ⟨h4, fun l hl h' => ?_, fun l D hl hD h' => ?_⟩
    · obtain ⟨r, hr⟩ := (death_pointsMap_birth hCJ hCZ hb hd hP hP' h4 hl).1 (h' C hC)
      obtain ⟨u, hu⟩ := h7 _ (h11 hl) fun D hD => by
        rw [← h1, hC.sdiff_iff] at hD
        rw [h10 hl hD.1 hD.2, h' D hD.1]
      refine ⟨s * t * (r * u), ?_⟩
      rw [h9, hr, Units.smul_def, map_zsmul, hu]
      simp
    · obtain ⟨h5, h6⟩ := death_pointsMap_birth hCJ hCZ hb hd hP hP' h4 hl
      rw [h9]
      by_cases h12 : l.countP (S · ⊆ C) = 1
      · have hne : D ≠ C := by
          rintro rfl
          exact h' h12
        obtain ⟨r, hr⟩ := h5 h12
        rw [hr, Units.smul_def, map_zsmul, h8 _ (h11 hl) (h1 ▸ hC.sdiff_iff.2 ⟨hD, hne⟩)
          (by rwa [h10 hl hD hne]), smul_zero, mul_zero]
      · rw [h6 h12, map_zero, mul_zero]

/-- **The group of a planar unlink.** -/
theorem IsGenerator.isPlanarCount (hg : T.IsGenerator g δ) {f : ℂ → ℝ}
    (hf : IsPicture o f) (hX : AreMarked V S (f ⁻¹' {0})) {K : Type*} [Fintype K] {c : X → K}
    (hc : Surjective c) (hcC : ∀ x y, c x = c y ↔ ∃ C, IsCircleOf (f ⁻¹' {0}) C ∧ S x ∪ S y ⊆ C) :
    (∀ x y a, T.point x (f ⁻¹' {0}) (T.point y _ a) = T.point y _ (T.point x _ a)) ∧
      (∃ (A : AddSubgroup ((K → Bool) → ℤ)) (π : A →+ T.Group (f ⁻¹' {0})), Surjective π) ∧
      IsPlanarCount c (fun x => T.point x (f ⁻¹' {0})) (g _) (δ _) := by
  classical
  have h := hg.hasCounts hf hX.univ
  have h3 {C x e} (hC : IsCircleOf (f ⁻¹' {0}) C) (hx : S x ⊆ C) : S e ⊆ C ↔ c e = c x := by
    refine ⟨fun he => (hcC e x).2 ⟨C, hC, union_subset he hx⟩, fun h => ?_⟩
    obtain ⟨D, hD, h4⟩ := (hcC e x).1 h
    obtain ⟨z, hz⟩ := hX.nonempty x
    obtain rfl := (hD.eq_or_disjoint hC).resolve_right fun h' => h'.le_bot ⟨h4 (.inr hz), hx hz⟩
    exact subset_union_left.trans h4
  refine ⟨fun x y => h.comm x trivial y trivial, ?_, ⟨fun l k hk => ?_, fun l hl hk => ?_,
    fun l e he => ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := T.exists_closure_eq_top hf
    choose p hp using fun C : {C | IsCircleOf (f ⁻¹' {0}) C} => hX.exists_point C.2
    have h4 : {C | IsCircleOf (f ⁻¹' {0}) C}.ncard ≤ Fintype.card K := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_le_card_of_injective (c ∘ p) fun C D h => Subtype.ext ?_
      obtain ⟨z, hz⟩ := hX.nonempty (p C)
      exact (C.2.eq_or_disjoint D.2).resolve_right fun h' =>
        h'.le_bot ⟨hp C hz, (h3 D.2 (hp D)).2 h hz⟩
    obtain ⟨π, hπ⟩ := exists_surjective_of_card_le (ι := K → Bool) (hs.trans (by
      rw [Fintype.card_fun, Fintype.card_bool]
      exact Nat.pow_le_pow_right two_pos h4)) hs'
    exact ⟨⊤, π.comp (AddSubgroup.subtype ⊤), fun a =>
      (hπ a).imp' (fun u => ⟨u, trivial⟩) fun _ => id⟩
  · obtain ⟨x, rfl⟩ := hc k
    obtain ⟨C, hC, hx⟩ := hX.exists_circle x
    refine h.eq_zero l (fun _ _ => trivial) hC ?_
    rw [List.countP_eq_zero.2 fun e he => by simpa [h3 hC hx] using hk e he]
    exact zero_ne_one
  · refine h.exists_eq l (fun _ _ => trivial) fun C hC => ?_
    obtain ⟨x, hx⟩ := hX.exists_point hC
    obtain ⟨e, he, he'⟩ := hk (c x)
    rw [List.countP_eq_length_filter]
    refine ((List.perm_ext_iff_of_nodup (hl.filter _) (List.nodup_singleton e)).2
      fun y => ?_).length_eq
    simp only [List.mem_filter, h3 hC hx, decide_eq_true_eq, List.mem_singleton]
    exact ⟨he' y, fun h => h ▸ he⟩
  · obtain ⟨C, hC, hx⟩ := hX.exists_circle e
    refine h.eq_zero (e :: l) (fun _ _ => trivial) hC ?_
    have h4 : l.countP (S · ⊆ C) = 1 := by
      by_contra h'
      exact he (h.eq_zero l (fun _ _ => trivial) hC h')
    simp [hx, h4]

end FurtherProofs.SingularCube.PlaneGroups
