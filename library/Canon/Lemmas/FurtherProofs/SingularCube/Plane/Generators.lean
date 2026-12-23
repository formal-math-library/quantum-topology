/-
Births and deaths of all circles of a curve in the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Circles

/-!
# Births and deaths of all circles of a curve in the plane

In groups of links over curves in the plane, the births of all circles of a curve lead from the
curve without circles to an element, and their deaths lead to a functional.  As births at different
places commute, both are unique up to sign.

## Main definitions and results

* `FurtherProofs.SingularCube.IsPicture.add_add`: two changes at different places, one of which
  removes a circle.
* `FurtherProofs.SingularCube.PlaneGroups.IsGenerator`: elements and functionals that belong to
  the births and to the deaths.
* `FurtherProofs.SingularCube.PlaneGroups.exists_isGenerator`: they exist.
-/

open Set Filter Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {o : ℂ → ℝ}

theorem IsPicture.isClosed {f : ℂ → ℝ} (hf : IsPicture o f) : IsClosed (f ⁻¹' {0}) :=
  isClosed_singleton.preimage hf.contDiff.continuous

section

variable {f φ ψ : ℂ → ℝ} (hf : IsPicture o f) (hφ : IsPicture o (f + φ)) (hψ : IsPicture o (f + ψ))
  (hd : Disjoint (tsupport φ) (tsupport ψ)) {C : Set ℂ} (hC : IsCircleOf (f ⁻¹' {0}) C)
  (h : (f + φ) ⁻¹' {0} = f ⁻¹' {0} \ C)
include hf hφ hψ hd hC h

/-- **Two changes at different places**, one of which removes a circle. -/
theorem IsPicture.add_add :
    IsPicture o (f + φ + ψ) ∧ (f + φ + ψ) ⁻¹' {0} = (f + ψ) ⁻¹' {0} \ C := by
  have hsum : f + φ + ψ = f + φ + (f + ψ) - f := by abel
  have h0 : ∀ z, φ =ᶠ[𝓝 z] 0 ∨ ψ =ᶠ[𝓝 z] 0 := fun z => by
    simp only [← notMem_tsupport_iff_eventuallyEq]
    exact not_and_or.1 fun hz => disjoint_left.1 hd hz.1 hz.2
  have hZ : (f + φ + ψ) ⁻¹' {0} = (f + ψ) ⁻¹' {0} \ C := by
    ext z
    have h1 : f z + φ z = 0 ↔ f z = 0 ∧ z ∉ C := Set.ext_iff.1 h z
    have h2 : z ∈ C → f z = 0 := @hC.subset z
    show f z + φ z + ψ z = 0 ↔ f z + ψ z = 0 ∧ z ∉ C
    rcases h0 z with hz | hz
    · have h3 : φ z = 0 := hz.self_of_nhds
      rw [h3, add_zero] at h1 ⊢
      tauto
    · have h3 : ψ z = 0 := hz.self_of_nhds
      rwa [h3, add_zero, add_zero]
  have hs : ContDiff ℝ ∞ (f + φ + ψ) := by
    rw [hsum]
    exact (hφ.contDiff.add hψ.contDiff).sub hf.contDiff
  have hCψ : IsCircleOf ((f + ψ) ⁻¹' {0}) C := by
    refine ⟨hC.isJordanCurve, fun z hz => ?_, hZ ▸ isClosed_singleton.preimage hs.continuous⟩
    have hfz : f z = 0 := hC.subset hz
    have h1 : f z + φ z ≠ 0 := fun h' => (h.le h').2 hz
    have h2 : ψ z = 0 := ((h0 z).resolve_left fun h' =>
      h1 (by rw [hfz, h'.self_of_nhds, Pi.zero_apply, add_zero])).self_of_nhds
    show f z + ψ z = 0
    rw [hfz, h2, add_zero]
  refine ⟨⟨hs, fun {z} hz => ?_, ?_, ?_⟩, hZ⟩
  · rcases h0 z with h | h
    · have h' : f + φ + ψ =ᶠ[𝓝 z] f + ψ := by
        filter_upwards [h] with w hw
        simp [hw]
      rw [h'.fderiv_eq]
      exact hψ.fderiv_ne_zero (h'.self_of_nhds ▸ hz)
    · have h' : f + φ + ψ =ᶠ[𝓝 z] f + φ := by
        filter_upwards [h] with w hw
        simp [hw]
      rw [h'.fderiv_eq]
      exact hφ.fderiv_ne_zero (h'.self_of_nhds ▸ hz)
  · rw [hsum]
    simpa using (hφ.eventuallyEq.add hψ.eventuallyEq).sub hf.eventuallyEq
  · rw [hZ]
    exact hψ.finite.subset fun D hD => IsCircleOf.of_sdiff hCψ hD

/-- Two changes at different places are independent if one of them removes a circle. -/
theorem IsPicture.areIndependent (hφ0 : 0 ≤ φ ∨ φ ≤ 0) (hψ0 : 0 ≤ ψ ∨ ψ ≤ 0) :
    AreIndependent o (f ⁻¹' {0}) (f ⁻¹' {0} \ C) ((f + ψ) ⁻¹' {0}) ((f + ψ) ⁻¹' {0} \ C) :=
  have h1 := hf.add_add hφ hψ hd hC h
  ⟨f, φ, ψ, hf, hφ, hψ, h1.1, rfl, h, rfl, h1.2, hφ0, hψ0, hd⟩

end

/-- The two changes can be undone. -/
theorem AreIndependent.symm {Z Z₁ Z₂ Z' : Set ℂ} (h : AreIndependent o Z Z₁ Z₂ Z') :
    AreIndependent o Z' Z₁ Z₂ Z := by
  obtain ⟨f, φ, ψ, h, h₁, h₂, h', rfl, rfl, rfl, rfl, hφ, hψ, hd⟩ := h
  have e₁ : f + φ + ψ + -ψ = f + φ := by abel
  have e₂ : f + φ + ψ + -φ = f + ψ := by abel
  have e : f + φ + ψ + -ψ + -φ = f := by abel
  exact ⟨f + φ + ψ, -ψ, -φ, h', by rwa [e₁], by rwa [e₂], by rwa [e], rfl, by rw [e₁], by rw [e₂],
    by rw [e], by simpa using hψ.symm, by simpa using hφ.symm, by simpa [tsupport] using hd.symm⟩

namespace AreIndependent

variable {Z Z₁ Z₂ Z' : Set ℂ} (h : AreIndependent o Z Z₁ Z₂ Z')
include h

/-- The two changes can be exchanged. -/
theorem swap : AreIndependent o Z Z₂ Z₁ Z' := by
  obtain ⟨f, φ, ψ, hf, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hφ, hψ, hd⟩ := h
  rw [add_right_comm] at h₃ h₇
  exact ⟨f, ψ, φ, hf, h₂, h₁, h₃, h₄, h₆, h₅, h₇, hψ, hφ, hd.symm⟩

/-- The first change can be undone. -/
theorem undo : AreIndependent o Z₁ Z Z' Z₂ := by
  obtain ⟨f, φ, ψ, hf, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hφ, hψ, hd⟩ := h
  have h8 : f + φ + -φ = f := add_neg_cancel_right f φ
  exact ⟨f + φ, -φ, ψ, h₁, h8.symm ▸ hf, h₃, h8.symm ▸ h₂, h₅, h8.symm ▸ h₄, h₇, h8.symm ▸ h₆,
    by simpa using hφ.symm, hψ, by simpa [tsupport] using hd⟩

end AreIndependent

/-- Each of the two changes is a change of one sign. -/
theorem AreIndependent.areInOrder {Z Z₁ Z₂ Z' : Set ℂ} (h : AreIndependent o Z Z₁ Z₂ Z') :
    AreInOrder o Z Z Z₁ ∧ AreInOrder o Z Z Z₂ := by
  obtain ⟨f, φ, ψ, hf, h₁, h₂, -, rfl, rfl, rfl, -, hφ, hψ, -⟩ := h
  exact ⟨areInOrder_of_le hf h₁ (by simpa using hφ), areInOrder_of_le hf h₂ (by simpa using hψ)⟩

/-- The change back. -/
theorem AreInOrder.reverse {Z Z' : Set ℂ} (h : AreInOrder o Z Z Z') : AreInOrder o Z' Z' Z := by
  obtain ⟨_, f, f', -, hf, hf', -, rfl, rfl, h⟩ := h
  exact areInOrder_of_le hf' hf (h.symm.imp And.left And.right)

/-- The cells of disjoint curves are disjoint if neither of them has points of the other one
inside. -/
theorem disjoint_cell_cell {C D : Set ℂ} (hC : IsJordanCurve C) (h : Disjoint C D)
    (hCD : Disjoint (inside C) D) (hDC : Disjoint (inside D) C) : Disjoint (cell C) (cell D) := by
  have hc : Disjoint (cell C) D := hCD.union_left h
  refine disjoint_left.2 fun x hxC hxD => ?_
  obtain ⟨y, hy⟩ := hC.nonempty
  refine disjoint_left.1 hDC (subset_inside_of_isPreconnected ?_ hc hxC
    (hxD.resolve_right (disjoint_left.1 hc hxC)) (Or.inr hy)) hy
  rw [hC.cell_eq_closure]
  exact hC.isConnected_inside.isPreconnected.closure

variable {X : Type*} {V S : X → Set ℂ} {T : PlaneGroups o V S}

theorem map_units_smul {A B : Type*} [AddCommGroup A] [AddCommGroup B] (m : A →+ B) (s : ℤˣ)
    (a : A) : m (s • a) = s • m a := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

/-- An element and a functional of an infinite cyclic group are unique up to sign if the value is
`1` or `-1`. -/
theorem exists_eq_smul_of_isUnit {A : Type*} [AddCommGroup A] (e : A ≃+ ℤ) {g g' : A}
    {δ δ' : A →+ ℤ} (h : IsUnit (δ g)) (h' : IsUnit (δ' g')) :
    (∃ s : ℤˣ, g = s • g') ∧ ∃ s : ℤˣ, δ = s • δ' := by
  have key : ∀ {g : A} {δ : A →+ ℤ}, IsUnit (δ g) →
      (∃ s : ℤˣ, g = s • e.symm 1) ∧ ∃ s : ℤˣ, δ = s • (e : A →+ ℤ) := by
    intro g δ h
    have h1 : ∀ x, x = e x • e.symm 1 := fun x => e.injective (by simp)
    have h2 : ∀ x, δ x = δ (e.symm 1) * e x := fun x => by
      conv_lhs => rw [h1 x, map_zsmul, smul_eq_mul, mul_comm]
    rw [h2, IsUnit.mul_iff] at h
    obtain ⟨⟨t, ht⟩, s, hs⟩ := h
    exact ⟨⟨s, by rw [Units.smul_def, hs, ← h1]⟩, t, AddMonoidHom.ext fun x => by
      rw [h2, ← ht]
      rfl⟩
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := key h
  obtain ⟨⟨s', rfl⟩, t', rfl⟩ := key h'
  exact ⟨⟨s * s'⁻¹, by rw [mul_smul, inv_smul_smul]⟩, t * t'⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- The map of a surface is unique up to sign. -/
theorem PlaneGroups.exists_forall_eq_smul {Z Z' : Set ℂ} {m m' : T.Group Z →+ T.Group Z'}
    (hm : T.IsMap Z Z' m) (hm' : T.IsMap Z Z' m') : ∃ s : ℤˣ, ∀ a, m a = s • m' a := by
  obtain ⟨f, -, -, hf, -, -, h, -⟩ := T.areInOrder hm
  obtain ⟨i, hi⟩ := T.exists_isMap ⟨f, f, f, hf, hf, hf, h, h, h, Or.inl ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨s, hs⟩ := T.exists_eq_smul hi
  obtain ⟨t, ht⟩ := T.exists_apply_eq (T.areInOrder hm) hi hm hm'
  refine ⟨s⁻¹ * t, fun a => ?_⟩
  rw [mul_smul, ← ht, hs, map_units_smul, inv_smul_smul]

variable (T) in
/-- The element `g` comes from births of all circles of the curve `Z`, one after the other, and the
functional `δ` from their deaths. -/
inductive PlaneGroups.IsBorn : (Z : Set ℂ) → T.Group Z → (T.Group Z →+ ℤ) → Prop
  | empty {f : ℂ → ℝ} {Z : Set ℂ} {g : T.Group Z} {δ : T.Group Z →+ ℤ} : IsPicture o f →
    f ⁻¹' {0} = Z → (∀ C, ¬IsCircleOf Z C) → IsUnit (δ g) → IsBorn Z g δ
  | birth {Z Z' C : Set ℂ} {g : T.Group Z} {δ : T.Group Z →+ ℤ} {b : T.Group Z →+ T.Group Z'}
    {d : T.Group Z' →+ T.Group Z} : IsBorn Z g δ → IsCircleOf Z' C → Disjoint (inside C) Z' →
    Z' \ C = Z → T.IsMap Z Z' b → T.IsMap Z' Z d → IsBorn Z' (b g) (δ.comp d)

namespace PlaneGroups.IsBorn

theorem isUnit {Z : Set ℂ} {g : T.Group Z} {δ : T.Group Z →+ ℤ} (h : T.IsBorn Z g δ)
    (h0 : ∀ C, ¬IsCircleOf Z C) : IsUnit (δ g) := by
  cases h with
  | empty _ _ _ h => exact h
  | birth _ hC => exact (h0 _ hC).elim

theorem union {Z C : Set ℂ} {g : T.Group Z} {δ : T.Group Z →+ ℤ} {b : T.Group Z →+ T.Group (Z ∪ C)}
    {d : T.Group (Z ∪ C) →+ T.Group Z} (h : T.IsBorn Z g δ) (hC : IsJordanCurve C)
    (hCZ : Disjoint (cell C) Z) (hb : T.IsMap Z (Z ∪ C) b) (hd : T.IsMap (Z ∪ C) Z d) :
    T.IsBorn (Z ∪ C) (b g) (δ.comp d) := by
  have hZC : (Z ∪ C) \ C = Z := by
    rw [union_sdiff_right, (hCZ.mono_left (subset_cell C)).symm.sdiff_eq_left]
  obtain ⟨f, -, -, hf, -, -, hfZ, -⟩ := T.areInOrder hb
  exact h.birth ⟨hC, subset_union_right, by rw [hZC, ← hfZ]; exact hf.isClosed⟩
    ((hCZ.mono_left (inside_subset_cell C)).union_right (disjoint_inside C)) hZC hb hd

end PlaneGroups.IsBorn

theorem IsPicture.exists_isBorn {f : ℂ → ℝ} (hf : IsPicture o f) :
    ∃ g δ, T.IsBorn (f ⁻¹' {0}) g δ := by
  refine hf.induction_on (p := fun Z => ∃ g δ, T.IsBorn Z g δ) (fun hf h => ?_)
    fun hC hCZ h ⟨g, δ, hg⟩ => ?_
  · obtain ⟨e⟩ := T.nonempty_equiv hf h
    exact ⟨e.symm 1, e, .empty hf rfl h (by simp)⟩
  · obtain ⟨b, hb⟩ := T.exists_isMap h
    obtain ⟨d, hd⟩ := T.exists_isMap h.reverse
    exact ⟨b g, δ.comp d, hg.union hC.isJordanCurve hCZ hb hd⟩

/-- The element and the functional are unique up to sign. -/
theorem PlaneGroups.IsBorn.exists_eq_smul {Z : Set ℂ} {g g' : T.Group Z} {δ δ' : T.Group Z →+ ℤ}
    (h : T.IsBorn Z g δ) (h' : T.IsBorn Z g' δ') :
    (∃ s : ℤˣ, g = s • g') ∧ ∃ s : ℤˣ, δ = s • δ' := by
  induction hn : {C | IsCircleOf Z C}.ncard using Nat.strong_induction_on
    generalizing Z with
  | _ n ih =>
  cases h with
  | empty hf hfZ h0 hu =>
    cases h' with
    | empty _ _ _ hu' =>
      subst hfZ
      obtain ⟨e⟩ := T.nonempty_equiv hf h0
      exact exists_eq_smul_of_isUnit e hu hu'
    | birth _ hC => exact (h0 _ hC).elim
  | @birth _ _ C g₁ δ₁ b d h₁ hC hCi hCZ hb hd =>
    cases h' with
    | empty _ _ h0 => exact (h0 _ hC).elim
    | @birth _ _ D g₂ δ₂ b' d' h₂ hD hDi hDZ hb' hd' =>
      subst hCZ hDZ
      obtain ⟨_, _, f, -, -, hf, -, -, rfl, -⟩ := T.areInOrder hb
      have hnC := hn ▸ (hC.ncard_sdiff_add_one hf.finite).le
      have hnD := hn ▸ (hD.ncard_sdiff_add_one hf.finite).le
      by_cases hCD : C = D
      · subst hCD
        obtain ⟨⟨s, rfl⟩, t, rfl⟩ := ih _ hnC h₁ h₂ rfl
        obtain ⟨s', hs⟩ := exists_forall_eq_smul hb hb'
        obtain ⟨t', ht⟩ := exists_forall_eq_smul hd hd'
        exact ⟨⟨s * s', by rw [map_units_smul, hs, smul_smul]⟩, t * t', AddMonoidHom.ext fun a => by
          rw [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, ht, map_units_smul, smul_smul]
          rfl⟩
      -- the curve without both circles
      obtain ⟨φ, hφ, hφ0, hφK, hφs⟩ := hf.exists_remove hC hCi
        hD.isJordanCurve.isCompact_cell.isClosed (disjoint_cell_cell hC.isJordanCurve
          ((hC.eq_or_disjoint hD).resolve_left hCD) (hCi.mono_right hD.subset)
            (hDi.mono_right hC.subset))
      obtain ⟨ψ, hψ, hψ0, hψK, hψs⟩ := hf.exists_remove hD hDi (isClosed_tsupport φ) hφK.symm
      have hI := hf.areIndependent hφ hψ hψK.symm hC hφ0 (hφs.symm.imp And.left And.left)
        (hψs.symm.imp And.left And.left)
      rw [hψ0] at hI
      obtain ⟨_, _, _, -, -, -, hf₀, -, -, -, hZ₀, -⟩ := id hI
      obtain ⟨g₀, δ₀, h₀⟩ : ∃ g δ, T.IsBorn ((f ⁻¹' {0} \ D) \ C) g δ := hZ₀ ▸ hf₀.exists_isBorn
      obtain ⟨hI₁, hI₂⟩ := hI.symm.areInOrder
      obtain ⟨b₁, hb₁⟩ := T.exists_isMap hI₁
      obtain ⟨d₁, hd₁⟩ := T.exists_isMap hI₁.reverse
      obtain ⟨b₂, hb₂⟩ := T.exists_isMap hI₂
      obtain ⟨d₂, hd₂⟩ := T.exists_isMap hI₂.reverse
      obtain ⟨⟨s₁, rfl⟩, t₁, rfl⟩ := ih _ hnC h₁ (h₀.birth (hC.sdiff_iff.2 ⟨hD, Ne.symm hCD⟩)
        (hDi.mono_right sdiff_subset) Set.sdiff_sdiff_comm hb₁ hd₁) rfl
      obtain ⟨⟨s₂, hs₂⟩, t₂, ht₂⟩ := ih _ hnD (h₀.birth (hD.sdiff_iff.2 ⟨hC, hCD⟩)
        (hCi.mono_right sdiff_subset) rfl hb₂ hd₂) h₂ rfl
      obtain ⟨s, hs⟩ := T.exists_comm hI.symm hb₁ hb hb₂ hb'
      obtain ⟨t, ht⟩ := T.exists_comm hI hd hd₁ hd' hd₂
      refine ⟨⟨s₁ * s * s₂, ?_⟩, t₁ * t * t₂, AddMonoidHom.ext fun a => ?_⟩
      · rw [map_units_smul, hs, hs₂, map_units_smul, smul_smul, smul_smul]
      · have h := DFunLike.congr_fun ht₂ (d' a)
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply] at h ⊢
        rw [ht, map_units_smul, h, smul_smul, smul_smul]

variable (T) in
/-- Elements `g` and functionals `δ` that belong to the births and to the deaths of all circles. -/
structure PlaneGroups.IsGenerator (g : ∀ Z, T.Group Z) (δ : ∀ Z, T.Group Z →+ ℤ) : Prop where
  isUnit {f : ℂ → ℝ} : IsPicture o f → (∀ C, ¬IsCircleOf (f ⁻¹' {0}) C) →
    IsUnit (δ _ (g (f ⁻¹' {0})))
  birth {Z C : Set ℂ} {b : T.Group Z →+ T.Group (Z ∪ C)} : IsJordanCurve C → Disjoint (cell C) Z →
    T.IsMap Z (Z ∪ C) b → ∃ s : ℤˣ, b (g Z) = s • g (Z ∪ C)
  death {Z C : Set ℂ} {d : T.Group (Z ∪ C) →+ T.Group Z} : IsJordanCurve C → Disjoint (cell C) Z →
    T.IsMap (Z ∪ C) Z d → ∃ s : ℤˣ, ∀ a, δ Z (d a) = s * δ (Z ∪ C) a

variable (T) in
/-- **The births of all circles** do not depend on their order. -/
theorem PlaneGroups.exists_isGenerator : ∃ g δ, T.IsGenerator g δ := by
  have h : ∀ Z, ∃ p : T.Group Z × (T.Group Z →+ ℤ), (∃ f, IsPicture o f ∧ f ⁻¹' {0} = Z) →
      T.IsBorn Z p.1 p.2 := fun Z => by
    by_cases hZ : ∃ f, IsPicture o f ∧ f ⁻¹' {0} = Z
    · obtain ⟨f, hf, rfl⟩ := hZ
      obtain ⟨g, δ, h⟩ := hf.exists_isBorn (T := T)
      exact ⟨(g, δ), fun _ => h⟩
    · exact ⟨0, fun h => (hZ h).elim⟩
  choose p hp using h
  have key : ∀ {Z C : Set ℂ} {b : T.Group Z →+ T.Group (Z ∪ C)}
      {d : T.Group (Z ∪ C) →+ T.Group Z}, IsJordanCurve C → Disjoint (cell C) Z →
      T.IsMap Z (Z ∪ C) b → T.IsMap (Z ∪ C) Z d →
        (∃ s : ℤˣ, b (p Z).1 = s • (p (Z ∪ C)).1) ∧
          ∃ s : ℤˣ, (p Z).2.comp d = s • (p (Z ∪ C)).2 := by
    intro Z C b d hC hCZ hb hd
    obtain ⟨f, -, f', hf, -, hf', hfZ, -, hf'Z, -⟩ := T.areInOrder hb
    exact ((hp Z ⟨f, hf, hfZ⟩).union hC hCZ hb hd).exists_eq_smul (hp _ ⟨f', hf', hf'Z⟩)
  refine ⟨fun Z => (p Z).1, fun Z => (p Z).2, fun {f} hf h0 => (hp _ ⟨f, hf, rfl⟩).isUnit h0,
    fun hC hCZ hb => ?_, fun hC hCZ hd => ?_⟩
  · obtain ⟨d, hd⟩ := T.exists_isMap (T.areInOrder hb).reverse
    exact (key hC hCZ hb hd).1
  · obtain ⟨b, hb⟩ := T.exists_isMap (T.areInOrder hd).reverse
    obtain ⟨s, hs⟩ := (key hC hCZ hb hd).2
    exact ⟨s, fun a => DFunLike.congr_fun hs a⟩

end FurtherProofs.SingularCube
