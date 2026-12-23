/-
The groups of curves with marked points are free.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Birth
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Generators
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# The groups of curves with marked points

If a curve has marked points on all circles, its group is free, and its rank is `2 ^ n` for `n`
circles.  A circle with nothing inside and a marked point on it give all elements from those of the
curve without this circle.  A circle that is born vanishes if it dies, or if two marked points of it
act.  These facts are proved together, by induction over the circles: the birth of another circle
commutes with the birth of the first one, also if it is born around it.

## Main results

* `FurtherProofs.SingularCube.PlaneGroups.exists_equiv_pi`: **the rank**.
* `FurtherProofs.SingularCube.PlaneGroups.exists_eq_birth_add`: **the elements**.
* `FurtherProofs.SingularCube.PlaneGroups.death_birth_eq_zero`
* `FurtherProofs.SingularCube.PlaneGroups.point_point`
-/

open Set Function Jordan

namespace FurtherProofs.SingularCube

/-- Generators give a map from a free group of at least their number. -/
theorem exists_surjective_of_card_le {ι A : Type*} [Fintype ι] [AddCommGroup A] {s : Finset A}
    (hs : s.card ≤ Fintype.card ι) (h : AddSubgroup.closure (s : Set A) = ⊤) :
    ∃ π : (ι → ℤ) →+ A, Surjective π := by
  classical
  obtain ⟨e⟩ : Nonempty (s ↪ ι) := Embedding.nonempty_of_card_le (by simpa using hs)
  set v : ι → A := extend e Subtype.val 0
  refine ⟨(Fintype.linearCombination ℤ v).toAddMonoidHom, ?_⟩
  show Surjective (Fintype.linearCombination ℤ v)
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff]
  intro a _
  have h1 : a ∈ AddSubgroup.closure (s : Set A) := h ▸ AddSubgroup.mem_top a
  rw [← Submodule.span_int_eq_addSubgroupClosure] at h1
  refine Submodule.span_mono (fun y hy => ?_) h1
  exact ⟨e ⟨y, hy⟩, e.injective.extend_apply _ _ _⟩

/-- A group with at most as many generators as the rank of a direct summand. -/
theorem apply_apply_eq_self_of_card_le {ι A B : Type*} [Fintype ι] [AddCommGroup A]
    [AddCommGroup B] (e : B ≃+ (ι → ℤ)) {s : Finset A} (hs : s.card ≤ Fintype.card ι)
    (hs' : AddSubgroup.closure (s : Set A) = ⊤) {i : B →+ A} {r : A →+ B} (h : ∀ b, r (i b) = b)
    (a : A) : i (r a) = a := by
  obtain ⟨π, hπ⟩ := exists_surjective_of_card_le hs hs'
  have h1 : Injective ((e.toAddMonoidHom.comp (r.comp π)).toIntLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (e.surjective.comp ((LeftInverse.surjective h).comp hπ))
  obtain ⟨u, rfl⟩ := hπ a
  obtain ⟨w, hw⟩ := hπ (i (r (π u)))
  rw [← hw]
  refine congrArg π (h1 (congrArg e ?_))
  show r (π w) = r (π u)
  rw [hw, h]

namespace PlaneGroups

variable {o : ℂ → ℝ} {X : Type*} {V S : X → Set ℂ} (T : PlaneGroups o V S) {Z C C' : Set ℂ}

/-- **The birth of the circle `C'`** is the same with the circle `C` and without it. -/
private theorem exists_birth_map {f : ℂ → ℝ} (hf : IsPicture o f) (hfZ : f ⁻¹' {0} = Z ∪ C' ∪ C)
    (hC : IsJordanCurve C) (hC' : IsJordanCurve C') (hCZ : Disjoint (cell C) (Z ∪ C'))
    (hC'Z : Disjoint (cell C') Z) {b' : T.Group Z →+ T.Group (Z ∪ C')}
    (hb' : T.IsMap Z (Z ∪ C') b') : AreInOrder o Z Z (Z ∪ C) ∧
      ∃ m : T.Group (Z ∪ C) →+ T.Group (Z ∪ C' ∪ C),
        (∀ b b₁, T.IsMap Z (Z ∪ C) b → T.IsMap (Z ∪ C') (Z ∪ C' ∪ C) b₁ →
          ∃ s : ℤˣ, ∀ a, m (b a) = s • b₁ (b' a)) ∧
        (∀ d d₁, T.IsMap (Z ∪ C) Z d → T.IsMap (Z ∪ C' ∪ C) (Z ∪ C') d₁ →
          ∃ s : ℤˣ, ∀ a, d₁ (m a) = s • b' (d a)) ∧
        ∀ x, S x ⊆ C → (Z ∪ C' ∪ C) ∩ V x = S x → ∀ a, m (T.point x _ a) = T.point x _ (m a) := by
  obtain ⟨f₀, -, f₁, hf₀, -, hf₁, hf₀Z, -, hf₁Z, -⟩ := T.areInOrder hb'
  have hZ : IsClosed Z := hf₀Z ▸ hf₀.isClosed
  have hZC' : IsClosed (Z ∪ C') := hf₁Z ▸ hf₁.isClosed
  have hC₁ : IsCircleOf (f ⁻¹' {0}) C := by
    refine ⟨hC, hfZ ▸ subset_union_right, ?_⟩
    rwa [hfZ, union_sdiff_right, (hCZ.mono_left (subset_cell C)).symm.sdiff_eq_left]
  have hCi : Disjoint (inside C) (f ⁻¹' {0}) :=
    hfZ ▸ (hCZ.mono_left (inside_subset_cell C)).union_right (disjoint_inside C)
  by_cases hCC' : Disjoint (cell C') C
  · have hU : (Z ∪ C' ∪ C) \ C = Z ∪ C' := by
      rw [union_sdiff_right, (hCZ.mono_left (subset_cell C)).symm.sdiff_eq_left]
    have hZC : Disjoint C Z := (hCZ.mono_left (subset_cell C)).mono_right subset_union_left
    have hU' : (Z ∪ C' ∪ C) \ C' = Z ∪ C := by
      rw [union_right_comm, union_sdiff_right, Disjoint.sdiff_eq_left]
      exact (disjoint_union_right.2 ⟨hC'Z, hCC'⟩).mono_left (subset_cell C') |>.symm
    have hC'₁ : IsCircleOf (f ⁻¹' {0}) C' := by
      refine ⟨hC', hfZ ▸ subset_union_right.trans subset_union_left, ?_⟩
      rw [hfZ, hU']
      exact hZ.union hC.isCompact.isClosed
    have hC'i : Disjoint (inside C') (f ⁻¹' {0}) := hfZ ▸ ((hC'Z.mono_left
      (inside_subset_cell C')).union_right (disjoint_inside C')).union_right
        (hCC'.mono_left (inside_subset_cell C'))
    obtain ⟨φ, hφ, hφ0, hφK, hφs⟩ := hf.exists_remove hC₁ hCi hC'.isCompact_cell.isClosed
      (disjoint_cell_cell hC ((hCZ.mono_left (subset_cell C)).mono_right subset_union_right)
        (hCZ.mono subset_union_left subset_union_right) (hCC'.mono_left (inside_subset_cell C')))
    obtain ⟨ψ, hψ, hψ0, hψK, hψs⟩ := hf.exists_remove hC'₁ hC'i (isClosed_tsupport φ) hφK.symm
    have hI := hf.areIndependent hφ hψ hψK.symm hC₁ hφ0 (hφs.symm.imp And.left And.left)
      (hψs.symm.imp And.left And.left)
    rw [hψ0, hfZ, hU, hU', union_sdiff_right, hZC.symm.sdiff_eq_left] at hI
    obtain ⟨m, hm⟩ := T.exists_isMap hI.areInOrder.2.reverse
    refine ⟨hI.symm.areInOrder.2, m, fun b b₁ hb hb₁ => ?_, fun d d₁ hd hd₁ => ?_,
      fun x hx hxV => ?_⟩
    · exact T.exists_comm hI.symm.swap hb hm hb' hb₁
    · exact T.exists_comm hI.symm.swap.undo.swap hm hd₁ hd hb'
    · refine T.map_point hm ((inter_subset_inter_left _ ?_).trans hxV.subset |>.antisymm
        fun z hz => ⟨.inr (hx hz), (hxV.superset hz).2⟩) hxV
      exact union_subset_union_left C subset_union_left
  · have h1 : C ⊆ inside C' := by
      obtain ⟨z, hz, hzC⟩ := not_disjoint_iff.1 hCC'
      have h1 : Disjoint C C' := (hCZ.mono_left (subset_cell C)).mono_right subset_union_right
      exact subset_inside_of_isPreconnected hC.isPreconnected h1 hzC
        (hz.resolve_right fun h => h1.le_bot ⟨hzC, h⟩)
    obtain ⟨g, hg, hgZ, hfg⟩ := hf₀.exists_birth hf hC₁ hCi
      (hf₀Z ▸ hCZ.mono_right subset_union_left)
    have h2 : AreInOrder o Z Z (Z ∪ C) := by
      have h2 := areInOrder_of_le hf₀ hg hfg.symm
      rwa [hgZ, hf₀Z] at h2
    exact ⟨h2, T.exists_around hC hC' h1 hC'Z hb' h2⟩

/-- In a curve with at most `n` circles, a circle that is born vanishes if it dies, or if two marked
points of it act. -/
private def HasBirths (n : ℕ) : Prop :=
  ∀ {Z C : Set ℂ} {b : T.Group Z →+ T.Group (Z ∪ C)} {d : T.Group (Z ∪ C) →+ T.Group Z} {P : Set X},
    IsJordanCurve C → Disjoint (cell C) Z → T.IsMap Z (Z ∪ C) b → T.IsMap (Z ∪ C) Z d →
    AreMarked (fun x : P => V x) (fun x => S x) (Z ∪ C) → {D | IsCircleOf (Z ∪ C) D}.ncard ≤ n →
      ∀ a, d (b a) = 0 ∧ ∀ x ∈ P, ∀ y ∈ P, S x ⊆ C → S y ⊆ C → T.point x _ (T.point y _ (b a)) = 0

/-- One more circle, if the rank is known without it. -/
private theorem exists_equiv_pi_and {ι : Type} [Fintype ι] (e : T.Group Z ≃+ (ι → ℤ))
    (hC : IsJordanCurve C) (hCZ : Disjoint (cell C) Z) {b : T.Group Z →+ T.Group (Z ∪ C)}
    {d : T.Group (Z ∪ C) →+ T.Group Z} (hb : T.IsMap Z (Z ∪ C) b) (hd : T.IsMap (Z ∪ C) Z d) {x : X}
    (hx : S x ⊆ C) (hxV : (Z ∪ C) ∩ V x = S x)
    (h : ∀ a, d (b a) = 0 ∧ T.point x _ (T.point x _ (b a)) = 0)
    (hι : 2 ^ {D | IsCircleOf (Z ∪ C) D}.ncard ≤ 2 * Fintype.card ι) :
    Nonempty (T.Group (Z ∪ C) ≃+ (ι ⊕ ι → ℤ)) ∧
      ∀ z, ∃ α β, z = b α + T.point x _ (b β) := by
  obtain ⟨s, h4⟩ := T.exists_death_point_birth hC hCZ hb hd hx hxV
  set i : T.Group Z × T.Group Z →+ T.Group (Z ∪ C) := b.coprod ((T.point x _).comp b)
  set r : T.Group (Z ∪ C) →+ T.Group Z × T.Group Z :=
    ((s : ℤ) • d.comp (T.point x _)).prod ((s : ℤ) • d)
  have h5 : ∀ a, r (i a) = a := by
    rintro ⟨α, β⟩
    show ((s : ℤ) • d (T.point x _ (b α + T.point x _ (b β))),
      (s : ℤ) • d (b α + T.point x _ (b β))) = (α, β)
    simp only [map_add, (h _).1, (h _).2, h4, add_zero, zero_add, Units.smul_def,
      smul_smul, Int.units_coe_mul_self, one_smul]
  obtain ⟨-, -, g, -, -, hg, -, -, hgZ, -⟩ := T.areInOrder hb
  have h6 := T.exists_closure_eq_top hg
  rw [hgZ] at h6
  obtain ⟨t, ht, ht'⟩ := h6
  set e' : T.Group Z × T.Group Z ≃+ (ι ⊕ ι → ℤ) :=
    (e.prodCongr e).trans (LinearEquiv.sumArrowLequivProdArrow ι ι ℤ ℤ).symm.toAddEquiv
  have h7 := apply_apply_eq_self_of_card_le e' (ht.trans (hι.trans_eq (by simp [two_mul]))) ht' h5
  exact ⟨⟨(AddEquiv.mk' ⟨r, i, h7, h5⟩ r.map_add).trans e'⟩, fun z => ⟨_, _, (h7 z).symm⟩⟩

variable {P : Set X} {n : ℕ}

variable {T} in
/-- The groups are free. -/
private theorem HasBirths.exists_equiv_pi (h : T.HasBirths n) {f : ℂ → ℝ} (hf : IsPicture o f)
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (f ⁻¹' {0}))
    (hn : {C | IsCircleOf (f ⁻¹' {0}) C}.ncard ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ {C | IsCircleOf (f ⁻¹' {0}) C}.ncard ∧
      Nonempty (T.Group (f ⁻¹' {0}) ≃+ (ι → ℤ)) := by
  refine hf.induction_on (p := fun Z => ∀ {P : Set X},
    AreMarked (fun x : P => V x) (fun x => S x) Z → {C | IsCircleOf Z C}.ncard ≤ n →
      ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ {C | IsCircleOf Z C}.ncard ∧
        Nonempty (T.Group Z ≃+ (ι → ℤ))) (fun {f} hf h _ _ _ => ?_)
    (fun {Z C} hC hCZ h' ih P hP hn => ?_) hP hn
  · obtain ⟨e⟩ := T.nonempty_equiv hf h
    refine ⟨Unit, inferInstance, ?_, ⟨e.trans (LinearEquiv.funUnique Unit ℤ ℤ).symm.toAddEquiv⟩⟩
    simp [h]
  · have h1 : (Z ∪ C) \ C = Z := (hCZ.mono_left (subset_cell C)).symm.sup_sdiff_cancel_right
    obtain ⟨b, hb⟩ := T.exists_isMap h'
    obtain ⟨d, hd⟩ := T.exists_isMap h'.reverse
    obtain ⟨x, hx⟩ := hP.exists_point hC
    obtain ⟨_, _, g, -, -, hg, -, -, hgZ, -⟩ := h'
    have h3 := hC.ncard_sdiff_add_one (hgZ ▸ hg.finite)
    rw [h1] at h3
    obtain ⟨ι, _, h2, ⟨e⟩⟩ := ih (h1 ▸ hP.sdiff hC) (by omega)
    have h4 : 2 ^ {D | IsCircleOf (Z ∪ C) D}.ncard = 2 * Fintype.card ι := by
      rw [← h3, h2, pow_succ, mul_comm]
    refine ⟨ι ⊕ ι, inferInstance, by rw [h4, Fintype.card_sum, two_mul],
      (T.exists_equiv_pi_and e hC.isJordanCurve hCZ hb hd hx (hP.inter_eq x) (fun a => ?_) h4.le).1⟩
    exact (h hC.isJordanCurve hCZ hb hd hP hn a).imp_right fun h' => h' x x.2 x x.2 hx hx

variable {T} in
/-- The elements of a group. -/
private theorem HasBirths.exists_eq_birth_add (h : T.HasBirths n) (hC : IsJordanCurve C)
    (hCZ : Disjoint (cell C) Z) {b : T.Group Z →+ T.Group (Z ∪ C)} (hb : T.IsMap Z (Z ∪ C) b)
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (Z ∪ C))
    (hn : {D | IsCircleOf (Z ∪ C) D}.ncard ≤ n) {x : X} (hxP : x ∈ P) (hx : S x ⊆ C)
    (z : T.Group (Z ∪ C)) : ∃ α β, z = b α + T.point x _ (b β) := by
  have h1 : (Z ∪ C) \ C = Z := (hCZ.mono_left (subset_cell C)).symm.sup_sdiff_cancel_right
  obtain ⟨d, hd⟩ := T.exists_isMap (T.areInOrder hb).reverse
  obtain ⟨f, _, g, hf, -, hg, rfl, -, hgZ, -⟩ := T.areInOrder hb
  have hC' : IsCircleOf (f ⁻¹' {0} ∪ C) C := ⟨hC, subset_union_right, h1.symm ▸
    isClosed_singleton.preimage hf.contDiff.continuous⟩
  have h3 := hC'.ncard_sdiff_add_one (hgZ ▸ hg.finite)
  rw [h1] at h3
  obtain ⟨ι, _, h2, ⟨e⟩⟩ := h.exists_equiv_pi hf (h1 ▸ hP.sdiff hC') (by omega)
  exact (T.exists_equiv_pi_and e hC hCZ hb hd hx (hP.inter_eq ⟨x, hxP⟩)
    (fun a => (h hC hCZ hb hd hP hn a).imp_right fun h' => h' x hxP x hxP hx hx)
    (by rw [← h3, h2, pow_succ, mul_comm] : _ = 2 * _).le).2 z

/-- **The births of circles**, by induction over their number. -/
private theorem hasBirths (n : ℕ) : T.HasBirths n := by
  induction n with
  | zero =>
    intro Z C b d P hC hCZ hb hd hP hn
    obtain ⟨f, -, g, hf, -, hg, hfZ, -, hgZ, -⟩ := T.areInOrder hb
    rw [Nat.le_zero, Set.ncard_eq_zero (hgZ ▸ hg.finite)] at hn
    refine (Set.eq_empty_iff_forall_notMem.1 hn C ⟨hC, subset_union_right, ?_⟩).elim
    rw [union_sdiff_right, (hCZ.mono_left (subset_cell C)).symm.sdiff_eq_left, ← hfZ]
    exact hf.isClosed
  | succ n ih =>
    intro Z C b d P hC hCZ hb hd hP hn
    obtain ⟨f, -, g, hf, -, hg, hfZ, -, hgZ, -⟩ := T.areInOrder hb
    have hZC : (Z ∪ C) \ C = Z := by
      rw [union_sdiff_right, (hCZ.mono_left (subset_cell C)).symm.sdiff_eq_left]
    have hC₁ : IsCircleOf (Z ∪ C) C :=
      ⟨hC, subset_union_right, hZC.symm ▸ hfZ ▸ hf.isClosed⟩
    have hnC := hC₁.ncard_sdiff_add_one (hgZ ▸ hg.finite)
    rw [hZC] at hnC
    by_cases h0 : ∀ D, ¬IsCircleOf Z D
    · subst hfZ
      obtain ⟨x₀, hx₀⟩ := hP.exists_point hC₁
      have h1 {x y : P} (hx : S x ⊆ C) (hy : S y ⊆ C) :=
        T.death_birth hf h0 hC hCZ hb hd hx (hP.inter_eq x) hy (hP.inter_eq y)
      exact fun a => ⟨(h1 hx₀ hx₀ a).1, fun x hx y hy hxC hyC => (h1 (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        hxC hyC a).2⟩
    push Not at h0
    obtain ⟨D, hD⟩ := h0
    -- without an innermost circle `C'`
    obtain ⟨Z₀, C', hC', h1, h2, h3⟩ : ∃ Z₀ C', IsCircleOf Z C' ∧ AreInOrder o Z₀ Z₀ Z ∧
        Z = Z₀ ∪ C' ∧ Disjoint (cell C') Z₀ := by
      subst hfZ
      obtain ⟨C', hC', -, hi⟩ := hf.exists_innermost hD
      obtain ⟨φ, hφ, hφ0, -, hφs⟩ := hf.exists_remove hC' hi isClosed_empty (disjoint_empty _)
      refine ⟨_, C', hC', areInOrder_of_le hφ hf (hφs.imp (fun h => add_le_of_nonpos_right h.1)
        fun h => le_add_of_nonneg_right h.1), ?_, ?_⟩
      · rw [hφ0, sdiff_union_of_subset hC'.subset]
      · rw [hφ0]
        exact disjoint_union_left.2 ⟨hi.mono_right sdiff_subset, disjoint_sdiff_right⟩
    subst h2
    obtain ⟨b', hb'⟩ := T.exists_isMap h1
    obtain ⟨h5, m, hm, hm', hmx⟩ := T.exists_birth_map hg hgZ hC hC'.isJordanCurve hCZ h3 hb'
    obtain ⟨b₁, hb₁⟩ := T.exists_isMap h5
    obtain ⟨d₁, hd₁⟩ := T.exists_isMap h5.reverse
    obtain ⟨s, hs⟩ := hm b₁ b hb₁ hb
    obtain ⟨t, ht⟩ := hm' d₁ d hd₁ hd
    have hCC' : Disjoint C C' := (hCZ.mono_left (subset_cell C)).mono_right subset_union_right
    have hC'₁ : IsCircleOf (Z₀ ∪ C' ∪ C) C' := hC₁.of_sdiff (hZC.symm ▸ hC')
    have hZC' : (Z₀ ∪ C' ∪ C) \ C' = Z₀ ∪ C := by
      rw [union_right_comm, union_sdiff_right, Disjoint.sdiff_eq_left]
      exact (disjoint_union_left.2 ⟨(h3.mono_left (subset_cell C')).symm, hCC'⟩)
    have hnC' := hC'₁.ncard_sdiff_add_one (hgZ ▸ hg.finite)
    rw [hZC'] at hnC'
    have h6 := ih hC (hCZ.mono_right subset_union_left) hb₁ hd₁ (hZC' ▸ hP.sdiff hC'₁) (by omega)
    have h7 (α) : d (b (b' α)) = 0 ∧ ∀ x ∈ P, ∀ y ∈ P, S x ⊆ C → S y ⊆ C →
        T.point x _ (T.point y _ (b (b' α))) = 0 := by
      have h8 : b (b' α) = s • m (b₁ α) := by
        rw [hs, smul_smul, Int.units_mul_self, one_smul]
      have h9 {x} (hx : x ∈ P) (hxC : S x ⊆ C) : x ∈ {x ∈ P | ¬S x ⊆ C'} := by
        obtain ⟨z, hz⟩ := hP.nonempty ⟨x, hx⟩
        exact ⟨hx, fun h => hCC'.le_bot ⟨hxC hz, h hz⟩⟩
      refine ⟨?_, fun x hx y hy hxC hyC => ?_⟩
      · rw [h8, map_units_smul, ht, (h6 α).1, map_zero, smul_zero, smul_zero]
      · rw [h8, map_units_smul, map_units_smul, ← hmx y hyC (hP.inter_eq ⟨y, hy⟩),
          ← hmx x hxC (hP.inter_eq ⟨x, hx⟩), (h6 α).2 x (h9 hx hxC) y (h9 hy hyC) hxC hyC, map_zero,
          smul_zero]
    -- a point of the circle `C'`
    have hP' := hZC ▸ hP.sdiff hC₁
    obtain ⟨⟨z, hz⟩, hzC'⟩ := hP'.exists_point hC'
    have hzV := hP.inter_eq ⟨z, hz.1⟩
    have hzV' := hP'.inter_eq ⟨z, hz⟩
    intro a
    obtain ⟨α, β, rfl⟩ := ih.exists_eq_birth_add hC'.isJordanCurve h3 hb' hP' (by omega) hz hzC' a
    refine ⟨?_, fun x hx y hy hxC hyC => ?_⟩
    · rw [map_add, map_add, (h7 α).1, T.map_point hb hzV' hzV, T.map_point hd hzV hzV', (h7 β).1,
        map_zero, add_zero]
    · obtain ⟨s₁, hs₁⟩ := T.exists_point_comm y z (Z₀ ∪ C' ∪ C)
      obtain ⟨s₂, hs₂⟩ := T.exists_point_comm x z (Z₀ ∪ C' ∪ C)
      rw [map_add, map_add, map_add, (h7 α).2 x hx y hy hxC hyC, T.map_point hb hzV' hzV, hs₁,
        map_units_smul, hs₂, (h7 β).2 x hx y hy hxC hyC, map_zero, smul_zero, smul_zero, add_zero]

/-- **The groups are free**, and their ranks are known. -/
theorem exists_equiv_pi {f : ℂ → ℝ} (hf : IsPicture o f)
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (f ⁻¹' {0})) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ {C | IsCircleOf (f ⁻¹' {0}) C}.ncard ∧
      Nonempty (T.Group (f ⁻¹' {0}) ≃+ (ι → ℤ)) :=
  HasBirths.exists_equiv_pi (T.hasBirths _) hf hP le_rfl

section

variable {T} {b : T.Group Z →+ T.Group (Z ∪ C)} {d : T.Group (Z ∪ C) →+ T.Group Z}
  (hC : IsJordanCurve C) (hCZ : Disjoint (cell C) Z) (hb : T.IsMap Z (Z ∪ C) b)
  (hd : T.IsMap (Z ∪ C) Z d) (hP : AreMarked (fun x : P => V x) (fun x => S x) (Z ∪ C))
include hC hCZ hb hP

/-- **The elements of a group** come from those without one circle, with a point of this circle or
without it. -/
theorem exists_eq_birth_add {x : X} (hxP : x ∈ P) (hx : S x ⊆ C) (z : T.Group (Z ∪ C)) :
    ∃ α β, z = b α + T.point x _ (b β) :=
  HasBirths.exists_eq_birth_add (T.hasBirths _) hC hCZ hb hP le_rfl hxP hx z

/-- **Two marked points of a circle.** -/
theorem point_point_of_subset {x y : X} (hxP : x ∈ P) (hx : S x ⊆ C) (hyP : y ∈ P) (hy : S y ⊆ C)
    (z : T.Group (Z ∪ C)) : T.point x _ (T.point y _ z) = 0 := by
  obtain ⟨d, hd⟩ := T.exists_isMap (T.areInOrder hb).reverse
  have h1 := T.hasBirths _ hC hCZ hb hd hP le_rfl
  obtain ⟨α, β, rfl⟩ := exists_eq_birth_add hC hCZ hb hP hyP hy z
  rw [map_add, map_add, (h1 α).2 x hxP y hyP hx hy, (h1 β).2 y hyP y hyP hy hy, map_zero, add_zero]

include hd

/-- **A circle that is born and dies.** -/
theorem death_birth_eq_zero (a : T.Group Z) : d (b a) = 0 :=
  (T.hasBirths _ hC hCZ hb hd hP le_rfl a).1

/-- An element vanishes if it dies with a circle, with a point on it or without it. -/
theorem eq_zero_of_death {x : X} (hxP : x ∈ P) (hx : S x ⊆ C) {z : T.Group (Z ∪ C)} (h : d z = 0)
    (h' : d (T.point x _ z) = 0) : z = 0 := by
  obtain ⟨s, h4⟩ := T.exists_death_point_birth hC hCZ hb hd hx (hP.inter_eq ⟨x, hxP⟩)
  obtain ⟨α, β, rfl⟩ := exists_eq_birth_add hC hCZ hb hP hxP hx z
  rw [map_add, death_birth_eq_zero hC hCZ hb hd hP, h4, zero_add, smul_eq_zero_iff_eq] at h
  rw [h, map_zero, map_zero, add_zero, h4, smul_eq_zero_iff_eq] at h'
  rw [h, h', map_zero, map_zero, add_zero]

end

/-- **A marked point acts twice.** -/
theorem point_point {f : ℂ → ℝ} (hf : IsPicture o f)
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (f ⁻¹' {0})) {x : X} (hx : x ∈ P)
    (a : T.Group (f ⁻¹' {0})) : T.point x _ (T.point x _ a) = 0 := by
  refine hf.induction_on (p := fun Z => ∀ {P : Set X},
    AreMarked (fun x : P => V x) (fun x => S x) Z → x ∈ P → ∀ a : T.Group Z,
      T.point x _ (T.point x _ a) = 0) (fun {f} hf h P hP hx => ?_)
      (fun {Z C} hC hCZ h ih P hP hx a => ?_) hP hx a
  · obtain ⟨C, hC, -⟩ := hP.exists_circle ⟨x, hx⟩
    exact (h C hC).elim
  · obtain ⟨b, hb⟩ := T.exists_isMap h
    by_cases hxC : S x ⊆ C
    · exact point_point_of_subset hC.isJordanCurve hCZ hb hP hx hxC hx hxC a
    have h1 : (Z ∪ C) \ C = Z := (hCZ.mono_left (subset_cell C)).symm.sup_sdiff_cancel_right
    have hP' := h1 ▸ hP.sdiff hC
    have h2 (α) : T.point x _ (T.point x _ (b α)) = 0 := by
      have h3 := T.map_point hb (hP'.inter_eq ⟨x, hx, hxC⟩) (hP.inter_eq ⟨x, hx⟩)
      rw [← h3, ← h3, ih hP' ⟨hx, hxC⟩, map_zero]
    obtain ⟨y, hy⟩ := hP.exists_point hC
    obtain ⟨α, β, rfl⟩ := exists_eq_birth_add hC.isJordanCurve hCZ hb hP y.2 hy a
    obtain ⟨s, hs⟩ := T.exists_point_comm x y (Z ∪ C)
    rw [map_add, map_add, h2, hs, map_units_smul, hs, h2, map_zero, smul_zero, smul_zero, add_zero]

end PlaneGroups

end FurtherProofs.SingularCube
