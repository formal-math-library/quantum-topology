/-
Windings that die in two handlebodies, with the values of a Chern class, under surgery.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bodies

/-!
# Labels of pairs of handlebodies under surgery

A pair of handlebodies carries the windings that die in both of them, with the values of a Chern
class there. Loops off a circle have windings before and after surgery on the circle, which relates
the labels of pairs on the two surfaces.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.IsWinding`: windings along a loop before and after surgery;
* `FurtherProofs.FloerNaturality.Cut.label`: the label of a pair with one more handle.

## Main results

* `FurtherProofs.FloerNaturality.Cut.mem_windings_addCut`: the windings of `V + c`;
* `FurtherProofs.FloerNaturality.Cut.label_chernLabel`: the label of `(V + c, X + c)`;
* `FurtherProofs.FloerNaturality.Cut.label_chernLabel_dual`: the label of `(V + c, X + e)`.
-/

noncomputable section

open Set Canon Bruschlinsky FloerAnalysis.BDC
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- The degrees along a circle that bounds in a body are windings of the body. -/
theorem Body.Bounds.degree_mem {V : Body F} {γ : SimpleClosedCurve (𝓡 2) F} (h : V.Bounds γ) :
    degree (curveMap γ) ∈ V.windings := by
  obtain ⟨u, p, hp, h⟩ := h
  refine Body.mem_windings.2 ⟨_, h, winding_conj u p fun t => ?_⟩
  rw [curveMap_exp, hp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

namespace Cut

variable (K : Cut F)

/-- The windings `L` are those along a loop off `A`, and `L₀` are the windings along this loop after
surgery. -/
def IsWinding (A : Set F) (L₀ : H1 K.base →ₗ[ℤ] ℤ) (L : H1 F →ₗ[ℤ] ℤ) : Prop :=
  ∃ (p : Path F.point F.point) (q : Path K.base.point K.base.point), (∀ t, p t ∉ A) ∧
    (∀ t, q t = K.cap.toFun (p t)) ∧ K.base.winding (FundamentalGroup.fromPath (.mk q)) = L₀ ∧
      F.winding (FundamentalGroup.fromPath (.mk p)) = L

variable {K} {A B : Set F} {L₀ L₀' : H1 K.base →ₗ[ℤ] ℤ} {L L' : H1 F →ₗ[ℤ] ℤ}

/-- Loops off a larger set. -/
theorem IsWinding.mono (h : K.IsWinding B L₀ L) (hAB : A ⊆ B) : K.IsWinding A L₀ L :=
  let ⟨p, q, hp, h⟩ := h
  ⟨p, q, fun t ht => hp t (hAB ht), h⟩

/-- The constant loop. -/
theorem isWinding_zero (hA : F.point ∉ A) : K.IsWinding A 0 0 :=
  ⟨.refl _, .refl _, fun _ => hA, fun _ => rfl, winding_one, winding_one⟩

/-- The windings along one loop after another. -/
theorem IsWinding.add (h : K.IsWinding A L₀ L) (h' : K.IsWinding A L₀' L') :
    K.IsWinding A (L₀ + L₀') (L + L') := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := h
  obtain ⟨p', q', hp', hq', rfl, rfl⟩ := h'
  refine ⟨p.trans p', q.trans q', Path.trans_mem (s := Aᶜ) hp hp', fun t => ?_, winding_trans _ _,
    winding_trans _ _⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hq _, hq' _]

/-- The windings along the inverse loop. -/
theorem IsWinding.neg (h : K.IsWinding A L₀ L) : K.IsWinding A (-L₀) (-L) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := h
  exact ⟨p.symm, q.symm, Path.symm_mem (s := Aᶜ) hp, fun t => hq _,
    winding_inv (FundamentalGroup.fromPath (.mk q)),
    winding_inv (FundamentalGroup.fromPath (.mk p))⟩

/-- The windings along loops off a set with images that die in a body. -/
def windings (K : Cut F) (hA : F.point ∉ A) (V : Body K.base) : AddSubgroup (H1 F →ₗ[ℤ] ℤ) where
  carrier := {L | ∃ L₀ ∈ V.windings, K.IsWinding A L₀ L}
  zero_mem' := ⟨0, zero_mem _, isWinding_zero hA⟩
  add_mem' := fun ⟨_, h₀, h⟩ ⟨_, h₀', h'⟩ => ⟨_, add_mem h₀ h₀', h.add h'⟩
  neg_mem' := fun ⟨_, h₀, h⟩ => ⟨_, neg_mem h₀, h.neg⟩

/-- Before surgery the value of a class is that of a lift. -/
theorem IsWinding.apply_eq (h : K.IsWinding A L₀ L) (hA : K.curve.range ⊆ A) {κ : H1 K.base}
    {κ' : H1 F} (hκ : K.LiftsClass κ κ') : L κ' = L₀ κ := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := h
  exact hκ.winding_eq (fun t ht => hp t (hA ht)) hq

/-- The windings along the loop before surgery determine those after surgery. -/
theorem IsWinding.unique (h : K.IsWinding A L₀ L) (h' : K.IsWinding B L₀' L)
    (hA : K.curve.range ⊆ A) (hB : K.curve.range ⊆ B) : L₀ = L₀' :=
  LinearMap.ext fun κ => by
    obtain ⟨κ', hκ⟩ := K.exists_liftsClass κ
    rw [← h.apply_eq hA hκ, ← h'.apply_eq hB hκ]

/-- Windings along loops off the circle that vanish after surgery are multiples of the degrees along
the circle. -/
theorem IsWinding.exists_smul_eq (h : K.IsWinding K.curve.range 0 L) :
    ∃ m : ℤ, L = m • degree (curveMap K.curve) := by
  obtain ⟨e⟩ := K.nonempty_dual
  obtain ⟨δ, -, hδ⟩ := exists_dualClass e.curve
  have h1 : degree (curveMap K.curve) δ * degree (curveMap K.curve) δ = 1 :=
    Int.isUnit_mul_self (Int.isUnit_iff_natAbs_eq.2 (hδ K.curve e.isTransverse.symm
      (inter_comm _ _ ▸ e.crossing)))
  have h0 : ∀ κ', degree (curveMap K.curve) κ' = 0 → L κ' = 0 := fun κ' hκ' => by
    obtain ⟨κ, hκ⟩ := exists_liftsClass_of_degree_eq_zero hκ'
    rw [h.apply_eq subset_rfl hκ, LinearMap.zero_apply]
  refine ⟨degree (curveMap K.curve) δ * L δ, LinearMap.ext fun κ' => ?_⟩
  have h2 := h0 (κ' - (degree (curveMap K.curve) κ' * degree (curveMap K.curve) δ) • δ) (by
    rw [map_sub, map_smul, smul_eq_mul, mul_assoc, h1, mul_one, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
  rw [h2, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Windings of a handlebody with one more handle**, over which the circle bounds. -/
theorem mem_windings_addCut {V : Body K.base} : L ∈ (K.addCut V).windings ↔
    ∃ L₀ ∈ V.windings, K.IsWinding K.curve.range L₀ L := by
  constructor
  · intro h
    refine Submodule.span_le (p := (K.windings K.notMem V).toIntSubmodule).2 ?_
      (Body.mem_windings_normalClosure.1 h)
    rintro _ ⟨_, ⟨p, q, hp, hq, hV, rfl⟩, rfl⟩
    exact ⟨_, Body.mem_windings.2 ⟨_, hV, rfl⟩, p, q, hp, hq, rfl, rfl⟩
  · rintro ⟨L₀, h₀, h⟩
    obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 h₀
    obtain ⟨e⟩ := K.nonempty_dual
    obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) x
    have hp' : ∀ t, p t ∉ K.curve.range := fun t ht => hp t (.inl ht)
    have h1 := h.add (IsWinding.neg ⟨p, q, hp', hq, rfl, rfl⟩)
    rw [add_neg_cancel] at h1
    obtain ⟨m, hm⟩ := h1.exists_smul_eq
    rw [← eq_sub_iff_add_eq, sub_neg_eq_add] at hm
    rw [hm]
    exact add_mem (Submodule.smul_mem _ _ (bounds_addCut V).degree_mem) (Body.mem_windings.2
      ⟨_, Subgroup.subset_normalClosure ⟨p, q, hp', hq, hx, rfl⟩, rfl⟩)

variable {e : K.Dual} {X : Body K.base}

/-- Windings along loops off the circle and a dual circle that vanish after surgery. -/
theorem IsWinding.eq_zero (h : K.IsWinding (K.curve.range ∪ e.curve.range) 0 L) : L = 0 := by
  obtain ⟨m, hm⟩ := (h.mono subset_union_left).exists_smul_eq
  obtain ⟨δ, hδ, hδ'⟩ := exists_dualClass e.curve
  have h1 := hδ' K.curve e.isTransverse.symm (inter_comm _ _ ▸ e.crossing)
  obtain ⟨p, q, hp, hq, -, rfl⟩ := h
  have h2 := hδ p fun t ht => hp t (.inr ht)
  rw [hm, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at h2
  obtain rfl := h2.resolve_right fun h0 => by simp [h0] at h1
  rw [hm, zero_smul]

/-- Windings along loops off both circles that die after surgery die in the handlebody with one more
handle, over which the dual circle bounds. -/
theorem IsWinding.mem_addDual (h : K.IsWinding (K.curve.range ∪ e.curve.range) L₀ L)
    (h₀ : L₀ ∈ X.windings) : L ∈ (K.addDual e X).windings := by
  obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 h₀
  obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) x
  have h1 := h.add (IsWinding.neg ⟨p, q, hp, hq, rfl, rfl⟩)
  rw [add_neg_cancel] at h1
  rw [eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h1.eq_zero)]
  exact Body.mem_windings.2 ⟨_, Subgroup.subset_normalClosure (.inl ⟨p, q, hp, hq, hx, rfl⟩), rfl⟩

/-- Windings along a loop off the circle that die in the handlebody with one more handle, over which
the dual circle bounds, are windings along a loop off both circles that die after surgery. -/
theorem IsWinding.of_mem_addDual (h : K.IsWinding K.curve.range L₀ L)
    (hL : L ∈ (K.addDual e X).windings) :
    L₀ ∈ X.windings ∧ K.IsWinding (K.curve.range ∪ e.curve.range) L₀ L := by
  have hA : F.point ∉ K.curve.range ∪ e.curve.range := fun h => h.elim K.notMem e.notMem
  obtain ⟨L₁, ⟨L₁₀, h₁₀, h₁⟩, m, rfl⟩ : ∃ L₁ ∈ K.windings hA X, ∃ m : ℤ,
      L₁ + m • degree (curveMap e.curve) = L := by
    have h1 : L ∈ (K.windings hA X).toIntSubmodule ⊔
        Submodule.span ℤ {degree (curveMap e.curve)} := by
      refine Submodule.span_le.2 ?_ (Body.mem_windings_normalClosure.1 hL)
      rintro _ ⟨_, ⟨p, q, hp, hq, hV, rfl⟩ | ⟨u, p, hp, rfl⟩, rfl⟩
      · exact Submodule.mem_sup_left
          ⟨_, Body.mem_windings.2 ⟨_, hV, rfl⟩, p, q, hp, hq, rfl, rfl⟩
      · refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
        rw [one_smul]
        refine (winding_conj u p fun t => ?_).symm
        rw [curveMap_exp, hp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    obtain ⟨L₁, h₁, L₂, h₂, hL⟩ := Submodule.mem_sup.1 h1
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 h₂
    exact ⟨L₁, h₁, m, hL⟩
  obtain ⟨δ, hδ, hδ'⟩ := exists_dualClass K.curve
  have h0 : ∀ {L₀ L}, K.IsWinding K.curve.range L₀ L → L δ = 0 := by
    rintro _ _ ⟨p, q, hp, -, -, rfl⟩
    exact hδ p hp
  have h2 := h0 h
  rw [LinearMap.add_apply, h0 (h₁.mono subset_union_left), zero_add, LinearMap.smul_apply,
    smul_eq_mul, mul_eq_zero] at h2
  have h3 := hδ' e.curve e.isTransverse e.crossing
  obtain rfl := h2.resolve_right fun h0 => by simp [h0] at h3
  rw [zero_smul, add_zero] at h ⊢
  obtain rfl := h.unique h₁ subset_rfl subset_union_left
  exact ⟨h₁₀, h₁⟩

variable (K) in
/-- The windings along loops off `A`, with the values that `Λ` prescribes after surgery. -/
def label (A : Set F) (Λ : Set ((H1 K.base →ₗ[ℤ] ℤ) × ℤ)) : Set ((H1 F →ₗ[ℤ] ℤ) × ℤ) :=
  {z | ∃ L₀, (L₀, z.2) ∈ Λ ∧ K.IsWinding A L₀ z.1}

/-- Labels with more values, for loops off a smaller set. -/
theorem label_mono {Λ Λ' : Set ((H1 K.base →ₗ[ℤ] ℤ) × ℤ)} (hAB : A ⊆ B) (h : Λ ⊆ Λ') :
    K.label B Λ ⊆ K.label A Λ' :=
  fun _ ⟨L₀, h₀, hL⟩ => ⟨L₀, h h₀, hL.mono hAB⟩

variable {V : Body K.base} {κ : H1 K.base} {κ' : H1 F}

/-- **The label of a pair with one more handle** over which the circle bounds on both sides. -/
theorem label_chernLabel (hκ : K.LiftsClass κ κ') :
    K.label K.curve.range (chernLabel V X κ) = chernLabel (K.addCut V) (K.addCut X) κ' := by
  ext ⟨L, k⟩
  constructor
  · rintro ⟨L₀, ⟨⟨h₁, h₂⟩, hk⟩, h⟩
    exact ⟨⟨mem_windings_addCut.2 ⟨L₀, h₁, h⟩, mem_windings_addCut.2 ⟨L₀, h₂, h⟩⟩,
      (h.apply_eq subset_rfl hκ).trans hk⟩
  · rintro ⟨⟨h₁, h₂⟩, hk⟩
    obtain ⟨L₀, h₀, h⟩ := mem_windings_addCut.1 h₁
    obtain ⟨L₀', h₀', h'⟩ := mem_windings_addCut.1 h₂
    obtain rfl := h.unique h' subset_rfl subset_rfl
    exact ⟨L₀, ⟨⟨h₀, h₀'⟩, (h.apply_eq subset_rfl hκ).symm.trans hk⟩, h⟩

/-- **The label of a pair with one more handle** over which the circle bounds on the first side and
a dual circle on the second one. -/
theorem label_chernLabel_dual (hκ : K.LiftsClass κ κ') :
    K.label (K.curve.range ∪ e.curve.range) (chernLabel V X κ) =
      chernLabel (K.addCut V) (K.addDual e X) κ' := by
  ext ⟨L, k⟩
  constructor
  · rintro ⟨L₀, ⟨⟨h₁, h₂⟩, hk⟩, h⟩
    exact ⟨⟨mem_windings_addCut.2 ⟨L₀, h₁, h.mono subset_union_left⟩, h.mem_addDual h₂⟩,
      (h.apply_eq subset_union_left hκ).trans hk⟩
  · rintro ⟨⟨h₁, h₂⟩, hk⟩
    obtain ⟨L₀, h₀, h⟩ := mem_windings_addCut.1 h₁
    obtain ⟨h₀', h'⟩ := h.of_mem_addDual h₂
    exact ⟨L₀, ⟨⟨h₀, h₀'⟩, (h.apply_eq subset_rfl hκ).symm.trans hk⟩, h'⟩

end Cut

end FurtherProofs.FloerNaturality

end
