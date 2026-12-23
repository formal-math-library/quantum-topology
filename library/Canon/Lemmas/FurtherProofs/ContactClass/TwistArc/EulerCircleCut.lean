/-
The Euler characteristic of a surface cut along a circle.
-/
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Surface.EulerArcCut

/-!
# The Euler characteristic of a surface cut along a circle

A circle with an annulus about it can be removed from a surface without changing the Euler
characteristic, because open annuli have Euler characteristic zero.

## Main results

* `Surface.eulerCharacteristic_annulus`: open annuli.
* `Surface.eulerCharacteristic_sdiff_circle`: removing the circle.
-/

open Set Function Topology AlgebraicTopology Metric

noncomputable section

namespace Surface

/-- An open annulus of the plane has Euler characteristic zero. -/
theorem eulerCharacteristic_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsHomologyFinite ↥{z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} 3 ∧
      eulerCharacteristic ↥{z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = 0 := by
  have : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Ioo a b))
  have h0 : ∀ z : ↥{z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, ‖(z : ℂ)‖ ≠ 0 := fun z => (ha.trans_lt z.2.1).ne'
  have hn : ∀ p : Circle × Ioo a b, ‖((p.2 : ℝ) : ℂ) * p.1‖ = p.2 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ha.trans p.2.2.1.le)]
  let e : Circle × Ioo a b ≃ₜ ↥{z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    { toFun := fun p => ⟨((p.2 : ℝ) : ℂ) * p.1, by
        rw [mem_ofPred_eq, hn]
        exact p.2.2⟩
      invFun := fun z => (⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (h0 z)])⟩, ⟨‖(z : ℂ)‖, z.2⟩)
      left_inv := fun p => by
        refine Prod.ext (Circle.ext ?_) (Subtype.ext (hn p))
        show ((p.2 : ℝ) : ℂ) * p.1 / ‖((p.2 : ℝ) : ℂ) * p.1‖ = p.1
        rw [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (ha.trans_lt p.2.2.1).ne')]
      right_inv := fun z => Subtype.ext (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (h0 z)))
      continuous_toFun := by fun_prop
      continuous_invFun := ((continuous_subtype_val.div (Complex.continuous_ofReal.comp
        continuous_subtype_val.norm) fun z => Complex.ofReal_ne_zero.2 (h0 z)).subtype_mk _).prodMk
        (continuous_subtype_val.norm.subtype_mk _) }
  exact ⟨h1.of_homeomorph e, by rw [← eulerCharacteristic_eq_of_homeomorph e, h2]⟩

/-- **Cutting along a circle** with an annulus about it does not change the Euler characteristic
of an open set. -/
theorem eulerCharacteristic_sdiff_circle {X : Type} [TopologicalSpace X] [T2Space X] {Y : Set X}
    {A : ℂ → X} {a c b : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b)
    (hA : ContinuousOn A {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) (hinj : InjOn A {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b})
    (ho : IsOpen (A '' {z | a < ‖z‖ ∧ ‖z‖ < b})) (hY : IsOpen Y)
    (hAY : A '' {z | a < ‖z‖ ∧ ‖z‖ < b} ⊆ Y) {N : ℕ}
    (hN : IsHomologyFinite ↥(Y \ A '' sphere 0 c) N) :
    eulerCharacteristic Y = eulerCharacteristic ↥(Y \ A '' sphere 0 c) := by
  set K : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hemb : IsEmbedding (K.domRestrict A) :=
    ((continuousOn_iff_continuous_domRestrict.1 hA).isClosedEmbedding
      (injOn_iff_injective.1 hinj)).isEmbedding
  have he : ∀ {s : Set ℂ}, s ⊆ K → Nonempty (s ≃ₜ ↥(A '' s)) := fun {s} hs =>
    ⟨(hemb.comp (IsEmbedding.inclusion hs)).toHomeomorph.trans (Homeomorph.setCongr (by
      rw [image_eq_range]
      rfl))⟩
  -- the annulus less the circle
  let R : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  have hR : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < c} ∪ {z | c < ‖z‖ ∧ ‖z‖ < b} = R \ sphere 0 c := by
    ext z
    simp only [mem_union, mem_ofPred_eq, R, Set.mem_sdiff, mem_sphere_zero_iff_norm]
    constructor
    · rintro (h | h)
      · exact ⟨⟨h.1, h.2.trans hcb⟩, h.2.ne⟩
      · exact ⟨⟨hac.trans h.1, h.2⟩, h.1.ne'⟩
    · exact fun h => (lt_or_gt_of_ne h.2).imp (fun h' => ⟨h.1.1, h'⟩) fun h' => ⟨h', h.1.2⟩
  have hopen : ∀ s t : ℝ, IsOpen {z : ℂ | s < ‖z‖ ∧ ‖z‖ < t} := fun s t =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨f₁, c₁⟩ := eulerCharacteristic_annulus ha hac
  obtain ⟨f₂, c₂⟩ := eulerCharacteristic_annulus (ha.trans hac.le) hcb
  obtain ⟨f₃, c₃⟩ := eulerCharacteristic_annulus ha (hac.trans hcb)
  have hemp : IsEmpty ↥({z : ℂ | a < ‖z‖ ∧ ‖z‖ < c} ∩ {z | c < ‖z‖ ∧ ‖z‖ < b}) :=
    ⟨fun z => lt_asymm z.2.1.2 z.2.2.1⟩
  obtain ⟨f, hχ⟩ := f₁.union_of_isOpen (hopen a c) (hopen c b) f₂
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le 3))
  rw [c₁, c₂, @eulerCharacteristic_of_isEmpty _ _ hemp, hR] at hχ
  rw [hR] at f
  -- the cover
  have hRK : R ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hSR : sphere 0 c ⊆ R := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ hac, hz ▸ hcb⟩
  have hS : IsClosed (A '' sphere 0 c) :=
    ((isCompact_sphere 0 c).image_of_continuousOn (hA.mono (hSR.trans hRK))).isClosed
  obtain ⟨e⟩ := he hRK
  obtain ⟨e'⟩ := he (sdiff_subset.trans hRK : R \ sphere 0 c ⊆ K)
  have hI : A '' (R \ sphere 0 c) = (Y \ A '' sphere 0 c) ∩ A '' R := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨hAY ⟨z, hz.1, rfl⟩, fun ⟨w, hw, e⟩ => hz.2 (hinj (hRK (hSR hw)) (hRK hz.1) e ▸ hw)⟩,
        z, hz.1, rfl⟩
    · rintro ⟨hx, z, hz, rfl⟩
      exact ⟨z, ⟨hz, fun h => hx.2 ⟨z, h, rfl⟩⟩, rfl⟩
  have hcov : (Y \ A '' sphere 0 c) ∪ A '' R = Y :=
    Subset.antisymm (union_subset sdiff_subset hAY) fun x hx =>
      (em (x ∈ A '' sphere 0 c)).symm.imp (fun h => ⟨hx, h⟩) fun h => image_mono hSR h
  have h := ((hN.mono (le_max_left N 4)).union_of_isOpen (hY.sdiff hS) ho
    ((f₃.of_homeomorph e).mono (le_max_of_le_right (by norm_num)))
    (hI ▸ (f.of_homeomorph e').mono (le_max_right N 4))).2
  rw [hcov, ← hI, ← eulerCharacteristic_eq_of_homeomorph e,
    ← eulerCharacteristic_eq_of_homeomorph e', hχ, c₃] at h
  rw [h]
  ring

end Surface

end
