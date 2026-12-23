import Canon.Lemmas.KTheory.AlgebraMaps

/-!
# Direct sums and odd automorphisms of tensor products

If the algebras consist of all endomorphisms of `W`, the tensor product with `W` preserves and
reflects direct sums and odd automorphisms.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory

namespace Supplements.AlgebraClasses

variable {τ : EquivariantTwist} {A : AlgebraTwist τ}
  {W P P' : GradedTwistedBundle τ A} {F F' : GradedTwistedBundle τ (.trivial τ)}
  {m : ∀ x, W.bundle.E x ⊗[ℂ] F.bundle.E x ≃ₗ[ℂ] P.bundle.E x}
  {m' : ∀ x, W.bundle.E x ⊗[ℂ] F'.bundle.E x ≃ₗ[ℂ] P'.bundle.E x}

namespace IsTensor

/-- A map of the second factors gives a map of the tensor products. -/
theorem exists_map (hm : IsTensor W F P m) (hm' : IsTensor W F' P' m') {s : ℂ}
    {h : ∀ x, F.bundle.E x →ₗ[ℂ] F'.bundle.E x} (hh : IsModuleMap s F F' h) :
    ∃ k, IsModuleMap s P P' k ∧ ∀ x w v, k x (m x (w ⊗ₜ v)) = m' x (w ⊗ₜ h x v) := by
  let k : ∀ x, P.bundle.E x →ₗ[ℂ] P'.bundle.E x := fun x =>
    (m' x).toLinearMap ∘ₗ (h x).lTensor _ ∘ₗ (m x).symm.toLinearMap
  have hk : ∀ x w v, k x (m x (w ⊗ₜ v)) = m' x (w ⊗ₜ h x v) := fun x w v => by simp [k]
  have hd : Continuous fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ W.bundle.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ F.bundle.E)) :=
    continuous_induced_dom
  refine ⟨k, ⟨continuous_iff_continuousAt.2 fun p₀ => continuousAt_of_tmul m hm.continuous k
    fun p _ => ?_, fun x v => ?_, fun x a v => ?_⟩, hk⟩
  · simp only [hk]
    exact ContinuousAt.comp (f := fun p : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E =>
      (⟨p.proj, (p.snd.1, h _ p.snd.2)⟩ : TotalSpace ℂ (W.bundle.whitneySum F'.bundle).E))
      hm'.continuous.continuousAt (continuousAt_whitneySum hd.fst.continuousAt
        (hh.continuous.comp hd.snd).continuousAt)
  · obtain ⟨t, rfl⟩ := (m x).surjective v
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v =>
      rw [hm.grading, hk, hk, hm'.grading, hh.grading, TensorProduct.tmul_smul, map_smul]
    | add s t hs ht => simp only [map_add, hs, ht, smul_add]
  · obtain ⟨t, rfl⟩ := (m x).surjective v
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => rw [hm.smul, hk, hk, hm'.smul]
    | add s t hs ht => simp only [map_add, hs, ht]

/-- A vector is given by its products with a nonzero one. -/
theorem tmul_injective {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {w : V} (hw : w ≠ 0) : Function.Injective fun v : V' => w ⊗ₜ[ℂ] v := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  refine Function.LeftInverse.injective (g := fun t => TensorProduct.lid ℂ V' (l.rTensor V' t))
    fun v => ?_
  simp [hl]

/-- A map of tensor products with a module that has all its endomorphisms from the algebras comes
from a map of the second factors. -/
theorem exists_descent (hW : ∀ x, Function.Bijective (W.moduleStructure.smul x))
    (hm : IsTensor W F P m) (hm' : IsTensor W F' P' m') {s : ℂ}
    {k : ∀ x, P.bundle.E x →ₗ[ℂ] P'.bundle.E x} (hk : IsModuleMap s P P' k) :
    ∃ h, IsModuleMap s F F' h ∧ ∀ x w v, k x (m x (w ⊗ₜ v)) = m' x (w ⊗ₜ h x v) := by
  have hn := nontrivial_fibre hW
  choose h hh using fun x =>
    AlgebraClasses.exists_descent (hW x) (hm.smul x) (hm'.smul x) (hk.smul x)
  refine ⟨h, ⟨continuous_iff_continuousAt.2 fun p₀ => ?_, fun x v => ?_, fun x a v => ?_⟩, hh⟩
  · obtain ⟨c, hc, hr⟩ := exists_frame hW p₀.proj
    obtain ⟨d, hd⟩ := exists_localChart F'.bundle p₀.proj
    obtain ⟨d', hd'⟩ := exists_localChart P'.bundle p₀.proj
    let w := frameVec c ⟨0, hr⟩
    have hp : ContinuousAt (fun p : TotalSpace ℂ F.bundle.E => p.proj) p₀ :=
      F.bundle.continuous_proj.continuousAt
    have hw : ContinuousAt (fun p : TotalSpace ℂ F.bundle.E =>
        (⟨p.proj, w p.proj⟩ : TotalSpace ℂ W.bundle.E)) p₀ :=
      c.continuousAt_vec hc hp continuousAt_const
    have hw₀ : w p₀.proj ≠ 0 := fun h0 => by
      have h₁ := frameCoord_frameVec c ⟨0, hr⟩ hc
      rw [show frameVec c ⟨0, hr⟩ p₀.proj = 0 from h0, map_zero] at h₁
      exact zero_ne_one h₁
    refine (d.continuousAt_iff hd).2 ⟨hp, ?_⟩
    refine continuousAt_of_family_apply (T := fun p : TotalSpace ℂ F.bundle.E => d'.coord p.proj ∘ₗ
      (m' p.proj).toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ (w p.proj) ∘ₗ d.vec p.proj) (fun u => ?_)
      ((d'.coord_injective hd').comp ((m' _).injective.comp
        ((tmul_injective hw₀).comp (d.vec_injective hd)))) ?_
    · exact ((d'.continuousAt_iff hd').1 (ContinuousAt.comp
        (f := fun p : TotalSpace ℂ F.bundle.E =>
          (⟨p.proj, (w p.proj, d.vec p.proj u)⟩ : TotalSpace ℂ (W.bundle.whitneySum F'.bundle).E))
        hm'.continuous.continuousAt
        (continuousAt_whitneySum hw (d.continuousAt_vec hd hp continuousAt_const)))).2
    · have h₁ := ((d'.continuousAt_iff hd').1 (ContinuousAt.comp
        (f := fun p : TotalSpace ℂ F.bundle.E =>
          (⟨p.proj, m p.proj (w p.proj ⊗ₜ p.snd)⟩ : TotalSpace ℂ P.bundle.E))
        hk.continuous.continuousAt (ContinuousAt.comp (f := fun p : TotalSpace ℂ F.bundle.E =>
          (⟨p.proj, (w p.proj, p.snd)⟩ : TotalSpace ℂ (W.bundle.whitneySum F.bundle).E))
          hm.continuous.continuousAt (continuousAt_whitneySum hw continuousAt_id)))).2
      refine h₁.congr ?_
      filter_upwards [hp (d.isOpen_dom.mem_nhds hd)] with p hpd
      show d'.coord p.proj (k p.proj (m p.proj (w p.proj ⊗ₜ p.snd))) =
        d'.coord p.proj (m' p.proj (w p.proj ⊗ₜ d.vec p.proj (d.coord p.proj (h p.proj p.snd))))
      rw [hh, d.vec_coord _ hpd]
  · obtain ⟨w, hw⟩ := exists_ne (0 : W.bundle.E x)
    have hw' : W.grading.toFun x w ≠ 0 := fun h0 => hw (by
      rw [← W.grading.toFun_toFun x w, h0, map_zero])
    refine tmul_injective hw' ((m' x).injective ?_)
    show m' x (_ ⊗ₜ _) = m' x (_ ⊗ₜ _)
    rw [← hh, ← hm.grading, hk.grading, hh, hm'.grading, TensorProduct.tmul_smul, map_smul]
  · rw [smul_trivial, smul_trivial, map_smul]

variable (hW : ∀ x, Function.Bijective (W.moduleStructure.smul x))

include hW

/-- A linear map of the second factors is zero if its product with the identity is. -/
theorem eq_of_tmul (m : ∀ x, W.bundle.E x ⊗[ℂ] F.bundle.E x ≃ₗ[ℂ] P.bundle.E x) {x : τ.space}
    {u v : F.bundle.E x} (h : ∀ w, m x (w ⊗ₜ u) = m x (w ⊗ₜ v)) : u = v := by
  have hn := nontrivial_fibre hW
  obtain ⟨w, hw⟩ := exists_ne (0 : W.bundle.E x)
  exact tmul_injective hw ((m x).injective (h w))

omit hW in
/-- Linear maps of tensor products that agree on products agree. -/
theorem map_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {x : τ.space} {f g : P.bundle.E x →ₗ[ℂ] V}
    (h : ∀ w v, f (m x (w ⊗ₜ v)) = g (m x (w ⊗ₜ v))) (v : P.bundle.E x) : f v = g v := by
  obtain ⟨t, rfl⟩ := (m x).surjective v
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v => exact h w v
  | add s t hs ht => simp only [map_add, hs, ht]

variable [Subsingleton τ.sym]

/-- **Odd automorphisms** of a tensor product come from those of the second factor. -/
theorem hasOddInvolution_iff (hm : IsTensor W F P m) :
    P.HasOddInvolution ↔ F.HasOddInvolution := by
  rw [hasOddInvolution_iff_maps, hasOddInvolution_iff_maps]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨u, hu, e⟩ := hm.exists_descent hW hm hk
    exact ⟨u, hu, fun x v => eq_of_tmul hW m fun w => by rw [← e, ← e, h, tmul_neg, map_neg]⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨k, hk, e⟩ := hm.exists_map hm hu
    exact ⟨k, hk, fun x => map_eq (m := m) (f := k x ∘ₗ k x) (g := -.id) fun w v => by
      simp [e, h, tmul_neg]⟩

/-- **Direct sums** of tensor products come from those of the second factors. -/
theorem isDirectSum_iff {P₁ P₂ : GradedTwistedBundle τ A}
    {F₁ F₂ : GradedTwistedBundle τ (.trivial τ)}
    {m₁ : ∀ x, W.bundle.E x ⊗[ℂ] F₁.bundle.E x ≃ₗ[ℂ] P₁.bundle.E x}
    {m₂ : ∀ x, W.bundle.E x ⊗[ℂ] F₂.bundle.E x ≃ₗ[ℂ] P₂.bundle.E x} (hm : IsTensor W F P m)
    (hm₁ : IsTensor W F₁ P₁ m₁) (hm₂ : IsTensor W F₂ P₂ m₂) :
    P.IsDirectSum P₁ P₂ ↔ F.IsDirectSum F₁ F₂ := by
  rw [isDirectSum_iff_maps, isDirectSum_iff_maps]
  constructor
  · rintro ⟨p₁, p₂, i₁, i₂, ⟨hp₁, hp₂, hi₁, hi₂⟩, h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨q₁, hq₁, a₁⟩ := hm.exists_descent hW hm₁ hp₁
    obtain ⟨q₂, hq₂, a₂⟩ := hm.exists_descent hW hm₂ hp₂
    obtain ⟨j₁, hj₁, b₁⟩ := hm₁.exists_descent hW hm hi₁
    obtain ⟨j₂, hj₂, b₂⟩ := hm₂.exists_descent hW hm hi₂
    exact ⟨q₁, q₂, j₁, j₂, ⟨hq₁, hq₂, hj₁, hj₂⟩,
      fun x v => eq_of_tmul hW m₁ fun w => by rw [← a₁, ← b₁, h₁],
      fun x v => eq_of_tmul hW m₂ fun w => by rw [← a₂, ← b₂, h₂],
      fun x v => eq_of_tmul hW m₂ fun w => by rw [← a₂, ← b₁, h₃, tmul_zero, map_zero],
      fun x v => eq_of_tmul hW m₁ fun w => by rw [← a₁, ← b₂, h₄, tmul_zero, map_zero],
      fun x v => eq_of_tmul hW m fun w => by rw [tmul_add, map_add, ← b₁, ← b₂, ← a₁, ← a₂, h₅]⟩
  · rintro ⟨q₁, q₂, j₁, j₂, ⟨hq₁, hq₂, hj₁, hj₂⟩, h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨p₁, hp₁, a₁⟩ := hm.exists_map hm₁ hq₁
    obtain ⟨p₂, hp₂, a₂⟩ := hm.exists_map hm₂ hq₂
    obtain ⟨i₁, hi₁, b₁⟩ := hm₁.exists_map hm hj₁
    obtain ⟨i₂, hi₂, b₂⟩ := hm₂.exists_map hm hj₂
    exact ⟨p₁, p₂, i₁, i₂, ⟨hp₁, hp₂, hi₁, hi₂⟩,
      fun x => map_eq (m := m₁) (f := p₁ x ∘ₗ i₁ x) (g := .id) fun w v => by simp [a₁, b₁, h₁],
      fun x => map_eq (m := m₂) (f := p₂ x ∘ₗ i₂ x) (g := .id) fun w v => by simp [a₂, b₂, h₂],
      fun x => map_eq (m := m₁) (f := p₂ x ∘ₗ i₁ x) (g := 0) fun w v => by simp [a₂, b₁, h₃],
      fun x => map_eq (m := m₂) (f := p₁ x ∘ₗ i₂ x) (g := 0) fun w v => by simp [a₁, b₂, h₄],
      fun x => map_eq (m := m) (f := i₁ x ∘ₗ p₁ x + i₂ x ∘ₗ p₂ x) (g := .id) fun w v => by
        simp [a₁, a₂, b₁, b₂, ← map_add, ← tmul_add, h₅]⟩

end IsTensor

end Supplements.AlgebraClasses
