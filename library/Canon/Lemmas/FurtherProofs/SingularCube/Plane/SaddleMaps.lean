/-
The maps of saddles between curves in the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Spanning

/-!
# Saddles between curves in the plane

Two circles of a bounded curve merge at a saddle.  Away from it the curve does not change, and the
other circles do not meet it.  Circles which are not around the saddle can be removed first.  Then
the births of the two circles lead to the birth of their sum, as one of them can be born later, and
the other one is isotopic to the sum.

## Main results

* `FurtherProofs.SingularCube.IsPicture.exists_isCircleOf`: bounded curves consist of circles.
* `FurtherProofs.SingularCube.PlaneGroups.IsGenerator.exists_saddle`: **the maps of saddles**.
-/

open Set Filter Function Jordan
open scoped Topology ContDiff

namespace FurtherProofs.SingularCube

variable {o : ℂ → ℝ}

/-- A curve is compact if there is none far away. -/
theorem IsPicture.isCompact (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f : ℂ → ℝ} (hf : IsPicture o f) :
    IsCompact (f ⁻¹' {0}) := by
  obtain ⟨K, hK, hKo⟩ := mem_cocompact.1 (ho.and hf.eventuallyEq)
  exact hK.of_isClosed_subset hf.isClosed fun z hz => by
    by_contra h
    exact (hKo h).1 ((hKo h).2.symm.trans hz)

/-- **A bounded curve consists of circles.** -/
theorem IsPicture.exists_isCircleOf (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f : ℂ → ℝ}
    (hf : IsPicture o f) {z : ℂ} (hz : f z = 0) : ∃ C, IsCircleOf (f ⁻¹' {0}) C ∧ z ∈ C := by
  obtain ⟨𝒞, h𝒞, h2, hd, h3⟩ := PlaneCurve.exists_circles (hf.isCompact ho) fun p hp =>
    ⟨univ, f, isOpen_univ, trivial, hf.contDiff.contDiffOn, hf.fderiv_ne_zero hp, rfl⟩
  obtain ⟨C, hC, hzC⟩ := h2.superset hz
  refine ⟨C, ⟨(h3 C hC).1, h2 ▸ subset_sUnion_of_mem hC, ?_⟩, hzC⟩
  have h4 : f ⁻¹' {0} \ C = ⋃ D ∈ 𝒞 \ {C}, D := by
    rw [← h2]
    ext y
    constructor
    · rintro ⟨⟨D, hD, hy⟩, hyC⟩
      exact mem_biUnion ⟨hD, fun h => hyC (h ▸ hy)⟩ hy
    · intro hy
      obtain ⟨D, ⟨hD, hne⟩, hy⟩ := mem_iUnion₂.1 hy
      exact ⟨⟨D, hD, hy⟩, disjoint_left.1 (hd hD hC hne) hy⟩
  rw [h4]
  exact (h𝒞.subset sdiff_subset).isClosed_biUnion fun D hD =>
    (IsJordanCurve.isCompact (h3 D hD.1).1).isClosed

/-- Circles away from a change are the same before and after it. -/
theorem IsCircleOf.of_eqOn {f f' : ℂ → ℝ} {W C : Set ℂ} (hC : IsCircleOf (f ⁻¹' {0}) C)
    (hf' : Continuous f') (hW : IsClosed W) (h : EqOn f f' Wᶜ) (hCW : Disjoint C W) :
    IsCircleOf (f' ⁻¹' {0}) C := by
  refine ⟨hC.isJordanCurve, fun z hz => ?_, ?_⟩
  · exact (h (disjoint_left.1 hCW hz)).symm.trans (hC.subset hz)
  · have h1 : f' ⁻¹' {0} \ C = f' ⁻¹' {0} ∩ (W ∪ f ⁻¹' {0} \ C) := by
      ext z
      have h2 (hz : z ∈ C) : z ∉ W := disjoint_left.1 hCW hz
      have h3 (hz : z ∉ W) : f z = 0 ↔ f' z = 0 := by rw [h hz]
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union, mem_preimage, mem_singleton_iff]
      tauto
    rw [h1]
    exact (isClosed_singleton.preimage hf').inter (hW.union hC.isClosed)

namespace AreInOrder

variable {Z₁ Z₂ Z₃ : Set ℂ} (h : AreInOrder o Z₁ Z₂ Z₃)
include h

theorem symm : AreInOrder o Z₃ Z₂ Z₁ := by
  obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃, h₄, h₅, h₆, h⟩ := h
  exact ⟨f₃, f₂, f₁, h₃, h₂, h₁, h₆, h₅, h₄, h.symm⟩

theorem left : AreInOrder o Z₁ Z₁ Z₂ := by
  obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃, rfl, rfl, rfl, h⟩ := h
  exact areInOrder_of_le h₁ h₂ (h.imp And.left And.right)

theorem outer : AreInOrder o Z₁ Z₁ Z₃ := by
  obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃, rfl, rfl, rfl, h⟩ := h
  exact areInOrder_of_le h₁ h₃ (h.imp (fun h => h.1.trans h.2) fun h => h.1.trans h.2)

end AreInOrder

namespace PlaneGroups

variable {X : Type*} {V S : X → Set ℂ} {T : PlaneGroups o V S}

/-- **Isotopic circles** `b` and `c` have the same births and deaths. -/
private theorem exists_isotopy {Z b c : Set ℂ} (hb : IsJordanCurve b) (hc : IsJordanCurve c)
    (hbZ : Disjoint (cell b) Z) (hcZ : Disjoint (cell c) Z)
    (h : AreInOrder o Z (Z ∪ b) (Z ∪ c) ∨ AreInOrder o Z (Z ∪ c) (Z ∪ b)) {P P' : Set X}
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (Z ∪ b))
    (hP' : AreMarked (fun x : P' => V x) (fun x => S x) (Z ∪ c)) {y : X} (hyP : y ∈ P)
    (hyP' : y ∈ P') (hy : S y ⊆ b ∩ c)
    {bb : T.Group Z →+ T.Group (Z ∪ b)} {bc : T.Group Z →+ T.Group (Z ∪ c)}
    {db : T.Group (Z ∪ b) →+ T.Group Z} {dc : T.Group (Z ∪ c) →+ T.Group Z}
    (hbb : T.IsMap _ _ bb) (hbc : T.IsMap _ _ bc) (hdb : T.IsMap _ _ db) (hdc : T.IsMap _ _ dc) :
    (∀ K, T.IsMap (Z ∪ b) (Z ∪ c) K → ∃ s : ℤˣ, ∀ α, K (bb α) = s • bc α) ∧
      ∀ K, T.IsMap (Z ∪ c) (Z ∪ b) K → ∃ s : ℤˣ, ∀ z, db (K z) = s • dc z := by
  rcases h with h | h
  · exact ⟨fun K hK => T.exists_apply_eq h hbb hK hbc,
      fun K hK => T.exists_apply_eq h.symm hK hdb hdc⟩
  have hyV := hP.inter_eq ⟨y, hyP⟩
  have hyV' := hP'.inter_eq ⟨y, hyP'⟩
  have h1 := death_birth_eq_zero hb hbZ hbb hdb hP
  have h3 := death_birth_eq_zero hc hcZ hbc hdc hP'
  obtain ⟨t, ht⟩ := T.exists_death_point_birth hb hbZ hbb hdb (hy.trans inter_subset_left) hyV
  obtain ⟨t', ht'⟩ := T.exists_death_point_birth hc hcZ hbc hdc (hy.trans inter_subset_right) hyV'
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨s, hs⟩ := T.exists_apply_eq h.symm hK hdc hdb
    refine ⟨s * t * t', fun α => sub_eq_zero.1 ?_⟩
    refine eq_zero_of_death hc hcZ hbc hdc hP' hyP' (hy.trans inter_subset_right) ?_ ?_
    · rw [map_sub, hs, map_units_smul, h1, h3, smul_zero, smul_zero, sub_zero]
    · rw [map_sub, ← T.map_point hK hyV hyV', map_sub, hs, ht, map_units_smul, map_units_smul, ht',
        smul_smul, smul_smul, mul_assoc (s * t), Int.units_mul_self, mul_one, sub_self]
  · obtain ⟨s, hs⟩ := T.exists_apply_eq h hbc hK hbb
    refine ⟨s * t * t', fun z => ?_⟩
    obtain ⟨α, β, rfl⟩ := exists_eq_birth_add hc hcZ hbc hP' hyP' (hy.trans inter_subset_right) z
    rw [map_add, map_add, T.map_point hK hyV' hyV, hs, hs, map_units_smul, h1, map_units_smul,
      map_units_smul, ht, map_add, h3, ht', smul_zero, zero_add, zero_add, smul_smul, smul_smul,
      mul_assoc (s * t), Int.units_mul_self, mul_one]

variable {g : ∀ Z, T.Group Z} {δ : ∀ Z, T.Group Z →+ ℤ}

/-- Signs are their own inverses. -/
private theorem smul_eq_comm {A : Type*} [AddCommGroup A] {s : ℤˣ} {a b : A} (h : a = s • b) :
    b = s • a := by
  rw [h, smul_smul, Int.units_mul_self, one_smul]

/-- **Saddles** without other circles around them. -/
private theorem IsGenerator.exists_saddle_of_union (hg : T.IsGenerator g δ) {Z a b c : Set ℂ}
    (ha : IsJordanCurve a) (hb : IsJordanCurve b) (hc : IsJordanCurve c)
    (h1 : AreInOrder o (Z ∪ b) (Z ∪ b ∪ a) (Z ∪ c))
    (h2 : AreInOrder o Z (Z ∪ b) (Z ∪ c) ∨ AreInOrder o Z (Z ∪ c) (Z ∪ b))
    (hab : Disjoint (cell a) b) (h0 : Disjoint (cell a ∪ cell b ∪ cell c) Z) {P P' : Set X}
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (Z ∪ b))
    (hP' : AreMarked (fun x : P' => V x) (fun x => S x) (Z ∪ c)) {y : X} (hyP : y ∈ P)
    (hyP' : y ∈ P') (hy : S y ⊆ b ∩ c) :
    (∀ F, T.IsMap (Z ∪ b ∪ a) (Z ∪ c) F → ∃ s : ℤˣ, F (g _) = s • g _) ∧
      ∀ F, T.IsMap (Z ∪ c) (Z ∪ b ∪ a) F → ∃ s : ℤˣ, ∀ z, δ _ (F z) = s * δ _ z := by
  obtain ⟨h3, hcZ⟩ := disjoint_union_left.1 h0
  obtain ⟨haZ, hbZ⟩ := disjoint_union_left.1 h3
  have haZb := disjoint_union_right.2 ⟨haZ, hab⟩
  obtain ⟨ba, hba⟩ := T.exists_isMap h1.left
  obtain ⟨da, hda⟩ := T.exists_isMap h1.left.reverse
  obtain ⟨K, hK⟩ := T.exists_isMap h1.outer
  obtain ⟨K', hK'⟩ := T.exists_isMap h1.outer.reverse
  have h4 : AreInOrder o Z Z (Z ∪ b) := h2.elim (·.left) (·.outer)
  have h5 : AreInOrder o Z Z (Z ∪ c) := h2.elim (·.outer) (·.left)
  obtain ⟨bb, hbb⟩ := T.exists_isMap h4
  obtain ⟨db, hdb⟩ := T.exists_isMap h4.reverse
  obtain ⟨bc, hbc⟩ := T.exists_isMap h5
  obtain ⟨dc, hdc⟩ := T.exists_isMap h5.reverse
  obtain ⟨h6, h7⟩ := exists_isotopy hb hc hbZ hcZ h2 hP hP' hyP hyP' hy hbb hbc hdb hdc
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · obtain ⟨s₁, hs₁⟩ := T.exists_apply_eq h1 hba hF hK
    obtain ⟨s₂, hs₂⟩ := hg.birth ha haZb hba
    obtain ⟨s₃, hs₃⟩ := hg.birth hb hbZ hbb
    obtain ⟨s₄, hs₄⟩ := hg.birth hc hcZ hbc
    obtain ⟨s₅, hs₅⟩ := h6 K hK
    refine ⟨s₂ * (s₁ * (s₃ * (s₅ * s₄))), ?_⟩
    rw [smul_eq_comm hs₂, map_units_smul, hs₁, smul_eq_comm hs₃, map_units_smul, hs₅, hs₄]
    simp only [mul_smul]
  · obtain ⟨s₁, hs₁⟩ := T.exists_apply_eq h1.symm hF hda hK'
    obtain ⟨s₂, hs₂⟩ := hg.death ha haZb hda
    obtain ⟨s₃, hs₃⟩ := hg.death hb hbZ hdb
    obtain ⟨s₄, hs₄⟩ := hg.death hc hcZ hdc
    obtain ⟨s₅, hs₅⟩ := h7 K' hK'
    refine ⟨s₂ * (s₁ * (s₃ * (s₅ * s₄))), fun z => ?_⟩
    rw [smul_eq_comm (hs₂ (F z)), hs₁, map_units_smul, smul_eq_comm (hs₃ (K' z)), hs₅,
      map_units_smul, hs₄]
    simp only [Units.smul_def, smul_eq_mul, Units.val_mul, mul_assoc]

/-- The birth of a circle leads to all births, and all deaths come from its death. -/
private theorem IsGenerator.birth_and_death (hg : T.IsGenerator g δ) {Z C : Set ℂ}
    (hC : IsCircleOf Z C) (h : Disjoint (inside C) Z) :
    (∀ b : T.Group (Z \ C) →+ T.Group Z, T.IsMap _ _ b → ∃ s : ℤˣ, b (g _) = s • g _) ∧
      ∀ d : T.Group Z →+ T.Group (Z \ C), T.IsMap _ _ d → ∃ s : ℤˣ, ∀ a, δ _ (d a) = s • δ _ a := by
  have h1 : Disjoint (cell C) (Z \ C) :=
    disjoint_union_left.2 ⟨h.mono_right sdiff_subset, disjoint_sdiff_right⟩
  have h2 : Z \ C ∪ C = Z := sdiff_union_of_subset hC.subset
  generalize Z \ C = Z' at h1 h2 ⊢
  subst h2
  exact ⟨fun b hb => hg.birth hC.isJordanCurve h1 hb, fun d hd => hg.death hC.isJordanCurve h1 hd⟩

/-- **Saddles** without other circles inside. -/
private theorem IsGenerator.exists_saddle_of_eq (hg : T.IsGenerator g δ) {f f' : ℂ → ℝ}
    (hf : IsPicture o f) (hf' : IsPicture o f') (hff' : f ≤ f' ∨ f' ≤ f) {Z a b c : Set ℂ}
    (hZ : IsClosed Z) (ha : IsJordanCurve a) (hb : IsJordanCurve b) (hc : IsJordanCurve c)
    (hfZ : f ⁻¹' {0} = Z ∪ b ∪ a) (hfZ' : f' ⁻¹' {0} = Z ∪ c) (hab : Disjoint (cell a) b)
    (h0 : Disjoint (cell a ∪ cell b ∪ cell c) Z) {P : Set X}
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (f ⁻¹' {0}))
    (hP' : AreMarked (fun x : P => V x) (fun x => S x) (f' ⁻¹' {0})) {x y : X} (hxP : x ∈ P)
    (hyP : y ∈ P) (hx : S x ⊆ a ∩ c) (hy : S y ⊆ b ∩ c) :
    (∀ F, T.IsMap (f ⁻¹' {0}) (f' ⁻¹' {0}) F → ∃ s : ℤˣ, F (g _) = s • g _) ∧
      ∀ F, T.IsMap (f' ⁻¹' {0}) (f ⁻¹' {0}) F → ∃ s : ℤˣ, ∀ z, δ _ (F z) = s * δ _ z := by
  have h1 (w : P) {p} (hp : p ∈ S w) : ∀ᶠ z in 𝓝 p, f z = 0 ↔ f' z = 0 := by
    have h2 : p ∈ V w := ((hP.inter_eq w).superset hp).2
    filter_upwards [(hP.isOpen w).mem_nhds h2] with z hz
    have h3 := (hP.inter_eq w).trans (hP'.inter_eq w).symm
    exact ⟨fun h => (h3.subset ⟨h, hz⟩).1, fun h => (h3.superset ⟨h, hz⟩).1⟩
  obtain ⟨p, hp⟩ := hP.nonempty ⟨x, hxP⟩
  obtain ⟨q, hq⟩ := hP.nonempty ⟨y, hyP⟩
  obtain ⟨h2, h3⟩ := hf.areInOrder_of_saddle hf' hff' hZ ha hb hc hfZ hfZ' hab h0 (hx hp) (hy hq)
    (h1 ⟨x, hxP⟩ hp) (h1 ⟨y, hyP⟩ hq)
  rw [hfZ] at hP ⊢
  rw [hfZ'] at hP' ⊢
  have haZb : Disjoint a (Z ∪ b) := (disjoint_union_right.2
    ⟨(disjoint_union_left.1 (disjoint_union_left.1 h0).1).1, hab⟩).mono_left (subset_cell a)
  have h4 : (Z ∪ b ∪ a) \ a = Z ∪ b := by rw [union_sdiff_right, haZb.symm.sdiff_eq_left]
  have h5 : IsCircleOf (Z ∪ b ∪ a) a :=
    ⟨ha, subset_union_right, h4.symm ▸ hZ.union hb.isCompact.isClosed⟩
  exact hg.exists_saddle_of_union (P := {x ∈ P | ¬S x ⊆ a}) ha hb hc h2 h3 hab h0
    (h4 ▸ hP.sdiff h5) hP' ⟨hyP, fun h => haZb.le_bot ⟨h hq, .inr (hy hq).1⟩⟩ hyP hy

/-- **Saddles**, by induction over the circles away from them. -/
private theorem IsGenerator.exists_saddle_aux (hg : T.IsGenerator g δ)
    (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f f' : ℂ → ℝ} (hf : IsPicture o f) (hf' : IsPicture o f')
    (hff' : f ≤ f' ∨ f' ≤ f) {P : Set X}
    (hP : AreMarked (fun x : P => V x) (fun x => S x) (f ⁻¹' {0}))
    (hP' : AreMarked (fun x : P => V x) (fun x => S x) (f' ⁻¹' {0})) {W : Set ℂ} (hW : IsClosed W)
    (hWc : IsPreconnected W) (hfW : EqOn f f' Wᶜ) {a b c : Set ℂ} (ha : IsCircleOf (f ⁻¹' {0}) a)
    (hb : IsCircleOf (f ⁻¹' {0}) b) (hc : IsCircleOf (f' ⁻¹' {0}) c) (haW : ¬Disjoint a W)
    (hbW : ¬Disjoint b W) (hcW : ¬Disjoint c W)
    (h : ∀ C, IsCircleOf (f ⁻¹' {0}) C → Disjoint C W ∨ C = a ∨ C = b)
    (h' : ∀ C, IsCircleOf (f' ⁻¹' {0}) C → Disjoint C W ∨ C = c) {x y : X} (hxP : x ∈ P)
    (hyP : y ∈ P) (hx : S x ⊆ a ∩ c) (hy : S y ⊆ b ∩ c) (hab : a ≠ b) :
    (∀ F, T.IsMap (f ⁻¹' {0}) (f' ⁻¹' {0}) F → ∃ s : ℤˣ, F (g _) = s • g _) ∧
      ∀ F, T.IsMap (f' ⁻¹' {0}) (f ⁻¹' {0}) F → ∃ s : ℤˣ, ∀ z, δ _ (F z) = s * δ _ z := by
  induction hn : {C | IsCircleOf (f ⁻¹' {0}) C ∧ Disjoint (cell C) W}.ncard generalizing f f' P with
  | zero =>
    rw [Set.ncard_eq_zero (hf.finite.subset fun C hC => hC.1)] at hn
    -- the other circles are around the saddle
    have h1 {C} (hC : IsCircleOf (f ⁻¹' {0}) C) (hCW : Disjoint C W) : W ⊆ inside C := by
      obtain ⟨w, hw, hwW⟩ := not_disjoint_iff.1 fun h => hn.subset ⟨hC, h⟩
      exact subset_inside_of_isPreconnected hWc hCW.symm hwW
        (hw.resolve_right fun h => disjoint_left.1 hCW h hwW)
    set Z := f ⁻¹' {0} \ (a ∪ b)
    have h2 {z} (hz : z ∈ Z) : ∃ C, IsCircleOf (f ⁻¹' {0}) C ∧ z ∈ C ∧ Disjoint C W := by
      obtain ⟨C, hC, hzC⟩ := hf.exists_isCircleOf ho hz.1
      refine ⟨C, hC, hzC, (h C hC).resolve_right ?_⟩
      rintro (rfl | rfl)
      · exact hz.2 (.inl hzC)
      · exact hz.2 (.inr hzC)
    have h3 {E} (hE : IsJordanCurve E) (hEW : ¬Disjoint E W)
        (hEC : ∀ C, IsCircleOf (f ⁻¹' {0}) C → Disjoint C W → Disjoint C E) :
        Disjoint (cell E) Z := disjoint_right.2 fun z hz hzE => by
      obtain ⟨C, hC, hzC, hCW⟩ := h2 hz
      obtain ⟨w, hw, hwW⟩ := not_disjoint_iff.1 hEW
      exact disjoint_left.1 (disjoint_inside E) (hE.cell_subset_inside_of_mem hC.isJordanCurve
        (hEC C hC hCW) hzC hzE (.inl (h1 hC hCW hwW))) hw
    have h4 {C} (hC : IsCircleOf (f ⁻¹' {0}) C) (hCW : Disjoint C W) :=
      hC.of_eqOn hf'.contDiff.continuous hW hfW hCW
    have h5 : f' ⁻¹' {0} = Z ∪ c := by
      refine Subset.antisymm (fun z hz => ?_) (union_subset (fun z hz => ?_) hc.subset)
      · obtain ⟨C, hC, hzC⟩ := hf'.exists_isCircleOf ho hz
        refine (h' C hC).elim (fun hCW => .inl ?_) fun h => .inr (h ▸ hzC)
        have h6 := hC.of_eqOn hf.contDiff.continuous hW hfW.symm hCW
        refine ⟨h6.subset hzC, ?_⟩
        rintro (hza | hzb)
        · exact haW (((h6.eq_or_disjoint ha).resolve_right fun h => h.le_bot ⟨hzC, hza⟩) ▸ hCW)
        · exact hbW (((h6.eq_or_disjoint hb).resolve_right fun h => h.le_bot ⟨hzC, hzb⟩) ▸ hCW)
      · obtain ⟨C, hC, hzC, hCW⟩ := h2 hz
        exact (h4 hC hCW).subset hzC
    have hZ : IsClosed Z := by
      show IsClosed (f ⁻¹' {0} \ (a ∪ b))
      rw [← Set.sdiff_inter_sdiff]
      exact ha.isClosed.inter hb.isClosed
    have h6 : Disjoint (cell a) Z := h3 ha.isJordanCurve haW fun C hC hCW =>
      (hC.eq_or_disjoint ha).resolve_left fun h => haW (h ▸ hCW)
    have h7 : Disjoint (cell b) Z := h3 hb.isJordanCurve hbW fun C hC hCW =>
      (hC.eq_or_disjoint hb).resolve_left fun h => hbW (h ▸ hCW)
    have h8 : Disjoint (cell c) Z := h3 hc.isJordanCurve hcW fun C hC hCW =>
      ((h4 hC hCW).eq_or_disjoint hc).resolve_left fun h => hcW (h ▸ hCW)
    have h9 : f ⁻¹' {0} = Z ∪ (a ∪ b) :=
      (sdiff_union_of_subset (union_subset ha.subset hb.subset)).symm
    by_cases h10 : Disjoint (cell a) b
    · exact hg.exists_saddle_of_eq hf hf' hff' hZ ha.isJordanCurve hb.isJordanCurve hc.isJordanCurve
        (by rw [h9, union_comm a, union_assoc]) h5 h10
        (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨h6, h7⟩, h8⟩) hP hP' hxP hyP hx hy
    · obtain ⟨z, hza, hzb⟩ := not_disjoint_iff.1 h10
      have h11 := ha.isJordanCurve.cell_subset_inside_of_mem hb.isJordanCurve
        ((ha.eq_or_disjoint hb).resolve_left hab).symm hzb hza
      exact hg.exists_saddle_of_eq hf hf' hff' hZ hb.isJordanCurve ha.isJordanCurve hc.isJordanCurve
        (by rw [h9, union_assoc]) h5 ((disjoint_inside a).mono_left h11)
        (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨h7, h6⟩, h8⟩) hP hP' hyP hxP hy hx
  | succ n ih =>
    obtain ⟨C, hC, hCW⟩ := Set.nonempty_of_ncard_ne_zero (hn.trans_ne n.succ_ne_zero)
    obtain ⟨D, hD, hDC, hDi⟩ := hf.exists_innermost hC
    have hDW : Disjoint (cell D) W := hCW.mono_left hDC
    have hDW' : Disjoint D W := hDW.mono_left (subset_cell D)
    have hD' := hD.of_eqOn hf'.contDiff.continuous hW hfW hDW'
    obtain ⟨φ, hφ, hφ0, hφW, hφs⟩ := hf.exists_remove hD hDi hW hDW
    obtain ⟨ψ, rfl⟩ : ∃ ψ, f' = f + ψ := ⟨f' - f, (add_sub_cancel f f').symm⟩
    have hψ (z) (hz : z ∉ W) : ψ z = 0 := by simpa using hfW hz
    have hd : Disjoint (tsupport φ) (tsupport ψ) := hφW.mono_right
      (closure_minimal (fun z hz => by_contra fun h => hz (hψ z h)) hW)
    have hψs : 0 ≤ ψ ∨ ψ ≤ 0 := by simpa using hff'
    obtain ⟨h1, h2⟩ := hf.add_add hφ hf' hd hD hφ0
    have hI := hf.areIndependent hφ hf' hd hD hφ0 (hφs.symm.imp And.left And.left) hψs
    have hne {E} (hE : ¬Disjoint E W) : E ≠ D := by
      rintro rfl
      exact hE hDW'
    have hPD {w} (hw : w ∈ P) {E} (hE : IsCircleOf (f ⁻¹' {0}) E) (hEW : ¬Disjoint E W)
        (hwE : S w ⊆ E) : w ∈ {x ∈ P | ¬S x ⊆ D} := by
      obtain ⟨z, hz⟩ := hP.nonempty ⟨w, hw⟩
      exact ⟨hw, fun h => ((hE.eq_or_disjoint hD).resolve_left (hne hEW)).le_bot ⟨hwE hz, h hz⟩⟩
    have h3 := hD.sdiff_iff.2 ⟨ha, hne haW⟩
    have h4 := hD.sdiff_iff.2 ⟨hb, hne hbW⟩
    have h5 := hD'.sdiff_iff.2 ⟨hc, hne hcW⟩
    have h6 := hP.sdiff hD
    have h7 := hP'.sdiff hD'
    rw [← hφ0] at h3 h4 h6
    rw [← h2] at h5 h7
    have h8 := ih hφ h1 (by simpa using hψs) h6 h7 (fun z hz => by simp [hψ z hz]) h3 h4 h5
      (fun C hC => h C (hD.of_sdiff (hφ0 ▸ hC))) (fun C hC => h' C (hD'.of_sdiff (h2 ▸ hC)))
      (hPD hxP ha haW (hx.trans inter_subset_left)) (hPD hyP hb hbW (hy.trans inter_subset_left)) ?_
    · rw [hφ0, h2] at h8
      have h9 : Disjoint (inside D) ((f + ψ) ⁻¹' {0}) := disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 hDi hz <| by
          have h9 : f z + ψ z = 0 := hz'
          rwa [hψ z (disjoint_left.1 hDW (.inl hz)), add_zero] at h9
      obtain ⟨h10, h11⟩ := hg.birth_and_death hD hDi
      obtain ⟨h12, h13⟩ := hg.birth_and_death hD' h9
      refine ⟨fun F hF => ?_, fun F hF => ?_⟩
      · obtain ⟨b, hb⟩ := T.exists_isMap hI.undo.areInOrder.1
        obtain ⟨b', hb'⟩ := T.exists_isMap hI.symm.areInOrder.2
        obtain ⟨m, hm⟩ := T.exists_isMap hI.undo.areInOrder.2
        obtain ⟨s, hs⟩ := T.exists_comm hI.undo hb hF hm hb'
        obtain ⟨s₁, hs₁⟩ := h10 b hb
        obtain ⟨s₂, hs₂⟩ := h8.1 m hm
        obtain ⟨s₃, hs₃⟩ := h12 b' hb'
        refine ⟨s₁ * (s * (s₂ * s₃)), ?_⟩
        rw [smul_eq_comm hs₁, map_units_smul, hs, hs₂, map_units_smul, hs₃]
        simp only [mul_smul]
      · obtain ⟨d, hd⟩ := T.exists_isMap hI.areInOrder.1
        obtain ⟨d', hd'⟩ := T.exists_isMap hI.swap.undo.areInOrder.2
        obtain ⟨m, hm⟩ := T.exists_isMap hI.symm.areInOrder.1
        obtain ⟨s, hs⟩ := T.exists_comm hI.swap.undo hF hd hd' hm
        obtain ⟨s₁, hs₁⟩ := h11 d hd
        obtain ⟨s₂, hs₂⟩ := h8.2 m hm
        obtain ⟨s₃, hs₃⟩ := h13 d' hd'
        refine ⟨s₁ * (s * (s₂ * s₃)), fun z => ?_⟩
        rw [smul_eq_comm (hs₁ (F z)), hs, map_units_smul, hs₂, hs₃]
        simp only [Units.smul_def, smul_eq_mul, Units.val_mul, mul_assoc]
    · rw [← Nat.add_right_cancel_iff, ← hn, ← Set.ncard_sdiff_singleton_add_one
        (s := {C | IsCircleOf (f ⁻¹' {0}) C ∧ Disjoint (cell C) W}) ⟨hD, hDW⟩
          (hf.finite.subset fun C hC => hC.1), hφ0]
      refine congrArg (Set.ncard · + 1) (ext fun C => ?_)
      rw [Set.mem_ofPred_eq, hD.sdiff_iff, and_right_comm]
      rfl

/-- **Saddles.**  If two circles merge, the births go to the births.  If a circle splits, the deaths
come from the deaths. -/
theorem IsGenerator.exists_saddle (hg : T.IsGenerator g δ) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    {f f' : ℂ → ℝ} (hf : IsPicture o f) (hf' : IsPicture o f') (hX : AreMarked V S (f ⁻¹' {0}))
    (hX' : AreMarked V S (f' ⁻¹' {0})) {W : Set ℂ} (hW : IsClosed W) (hWc : IsPreconnected W)
    (hfW : EqOn f f' Wᶜ) (hff' : f ≤ f' ∨ f' ≤ f) {a b c : Set ℂ} (ha : IsCircleOf (f ⁻¹' {0}) a)
    (hb : IsCircleOf (f ⁻¹' {0}) b) (hc : IsCircleOf (f' ⁻¹' {0}) c)
    (habW : ∀ C, IsCircleOf (f ⁻¹' {0}) C → Disjoint C W ∨ C = a ∨ C = b)
    (hcW : ∀ C, IsCircleOf (f' ⁻¹' {0}) C → Disjoint C W ∨ C = c) {x y : X} (hx : S x ⊆ a ∩ c)
    (hy : S y ⊆ b ∩ c) (hab : a ≠ b) :
    (∀ F, T.IsMap (f ⁻¹' {0}) (f' ⁻¹' {0}) F → ∃ s : ℤˣ, F (g _) = s • g _) ∧
      ∀ F, T.IsMap (f' ⁻¹' {0}) (f ⁻¹' {0}) F → ∃ s : ℤˣ, ∀ z, δ _ (F z) = s * δ _ z := by
  obtain ⟨p, hp⟩ := hX.nonempty x
  obtain ⟨q, hq⟩ := hX.nonempty y
  have h1 {a b p q} (ha : IsCircleOf (f ⁻¹' {0}) a) (hb : IsCircleOf (f ⁻¹' {0}) b)
      (hp : p ∈ a ∩ c) (hq : q ∈ b ∩ c) (hab : a ≠ b) : ¬Disjoint a W := fun h => by
    obtain rfl := ((ha.of_eqOn hf'.contDiff.continuous hW hfW h).eq_or_disjoint hc).resolve_right
      fun h => h.le_bot hp
    exact (ha.eq_or_disjoint hb).elim hab fun h => h.le_bot hq.symm
  refine hg.exists_saddle_aux ho hf hf' hff' hX.univ hX'.univ hW hWc hfW ha hb hc
    (h1 ha hb (hx hp) (hy hq) hab) (h1 hb ha (hy hq) (hx hp) hab.symm) (fun h => ?_) habW hcW
      (mem_univ x) (mem_univ y) hx hy hab
  have h2 := hc.of_eqOn hf.contDiff.continuous hW hfW.symm h
  exact hab (((ha.eq_or_disjoint h2).resolve_right fun h => h.le_bot (hx hp)).trans
    ((hb.eq_or_disjoint h2).resolve_right fun h => h.le_bot (hy hq)).symm)

end PlaneGroups

end FurtherProofs.SingularCube
