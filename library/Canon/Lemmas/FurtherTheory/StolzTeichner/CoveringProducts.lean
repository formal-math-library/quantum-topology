import Canon.Lemmas.FurtherTheory.StolzTeichner.CoveringMaps

/-!
# Products of functions on finite coverings

## Main definitions

* `FurtherTheory.FiniteCovering.mul r₂ r₁`: the product of functions on two images of a covering.

## Main results

* `FurtherTheory.FiniteCovering.isTensor_mul`: the functions on a fibre product of two coverings are
  the tensor product.
* `FurtherTheory.FiniteCovering.isTensorOver_mul`: the functions on the fibre product over a third
  covering are the tensor product over the functions on this one.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory.FiniteCovering

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}} {M M₁ M₂ A : FiniteCovering S} {N : Opens S.space}

/-- The image of a section under a map of coverings. -/
abbrev Map.push (r : Map (.id S) M M₁) (σ : M.Section N) : M₁.Section N :=
  r.onSection (V := N) le_rfl σ

variable (r₂ : Map (.id S) M M₂) (r₁ : Map (.id S) M M₁)

/-- The product of the values of two functions on images of a covering. -/
def mulValue {V U : Opens S.space} (h : V ≤ U) (σ : M.Section V) :
    (M₂.sheaf (functionsSheaf S)).sections U →ₗ[ℂ] (M₁.sheaf (functionsSheaf S)).sections U →ₗ[ℂ]
      (functionsSheaf S).sections V :=
  ((mulBilinear S).app V).compl₁₂ (value h (r₂.push σ)) (value h (r₁.push σ))

/-- The product of functions on two images of a covering. -/
def mul : Bilinear (M₂.sheaf (functionsSheaf S)) (M₁.sheaf (functionsSheaf S))
    (M.sheaf (functionsSheaf S)) where
  app U := LinearMap.mk₂ ℂ
    (fun x y => ⟨fun j => mulValue r₂ r₁ j.1.2 j.2 x y, fun V V' h σ => by
      refine ((mulBilinear S).natural h _ _).symm.trans ?_
      rw [restrict_value, restrict_value]
      rfl⟩)
    (fun x x' y => ext_value fun V h σ => (mulValue r₂ r₁ h σ).map_add₂ x x' y)
    (fun c x y => ext_value fun V h σ => (mulValue r₂ r₁ h σ).map_smul₂ c x y)
    (fun x y y' => ext_value fun V h σ => map_add (mulValue r₂ r₁ h σ x) y y')
    (fun c x y => ext_value fun V h σ => map_smul (mulValue r₂ r₁ h σ x) c y)
  continuous U := continuous_induced_rng.2 (continuous_pi fun j =>
    ((mulBilinear S).continuous j.1.1).comp
      (((continuous_value' j.1.2 _).comp continuous_fst).prodMk
        ((continuous_value' j.1.2 _).comp continuous_snd)))
  natural h x y := rfl
  app_smul_left U a x y := ext_value fun V h σ => (mulBilinear S).app_smul_left V _ _ _
  app_smul_right_even U a x y ha := ext_value fun V h σ =>
    (mulBilinear S).app_smul_right_even V _ _ _ (by rw [← (S.restrict h).map_parity, ha])
  app_smul_right_odd U a x y ha := ext_value fun V h σ =>
    (mulBilinear S).app_smul_right_odd V _ _ _ (by rw [← (S.restrict h).map_parity, ha, map_neg])
  app_parity U x y := ext_value fun V h σ => (mulBilinear S).app_parity V _ _

theorem mul_truthValue (U : Opens S.space) (p q : Prop) :
    (mulBilinear S).app U (truthValue S U p) (truthValue S U q) = truthValue S U (p ∧ q) := by
  by_cases hp : p
  · rw [truthValue_of hp, and_iff_right hp]
    exact one_mul (M := S.functions U) _
  · rw [truthValue_of_not hp, truthValue_of_not (p := p ∧ q) fun h => hp h.1, map_zero,
      LinearMap.zero_apply]

variable {r₂ r₁}

theorem value_mul_delta {e₂ : M₂.Section N} {e₁ : M₁.Section N} {U : Opens S.space} (h : U ≤ N)
    (σ : M.Section U) {p : Prop} (hp : ∀ t : U, (r₂.push σ).1 t = e₂.1 ⟨t, h t.2⟩ ∧
      (r₁.push σ).1 t = e₁.1 ⟨t, h t.2⟩ ↔ p) :
    value h σ ((mul r₂ r₁).app N (delta e₂) (delta e₁)) = truthValue S U p := by
  refine (functionsSheaf S).ext_near fun s hs => ?_
  obtain ⟨W₂, h₂, p₂, hs₂, hp₂⟩ := agree_near (r₂.push σ) (e₂.restrict h) hs
  obtain ⟨W₁, h₁, p₁, hs₁, hp₁⟩ := agree_near (r₁.push σ) (e₁.restrict h) hs
  have hW : W₂ ⊓ W₁ ≤ U := inf_le_left.trans h₂
  have hp' : p ↔ p₂ ∧ p₁ :=
    (hp ⟨s, hs⟩).symm.trans (and_congr (hp₂ ⟨s, hs₂⟩) (hp₁ ⟨s, hs₁⟩))
  refine ⟨W₂ ⊓ W₁, hW, ⟨hs₂, hs₁⟩, ?_⟩
  rw [restrict_value, restrict_truthValue, hp', ← mul_truthValue]
  exact congrArg₂ (fun a b => (mulBilinear S).app _ a b)
    (value_delta e₂ _ (r₂.push (σ.restrict hW)) fun t => hp₂ ⟨t, t.2.1⟩)
    (value_delta e₁ _ (r₁.push (σ.restrict hW)) fun t => hp₁ ⟨t, t.2.2⟩)

theorem mul_delta (hr : ∀ s, Function.Injective fun m => (r₂.app s m, r₁.app s m))
    (e : M.Section N) : (mul r₂ r₁).app N (delta (r₂.push e)) (delta (r₁.push e)) = delta e := by
  refine ext_value fun U h σ => (functionsSheaf S).ext_near fun s hs => ?_
  obtain ⟨W, hW, p, hs', hp⟩ := agree_near σ (e.restrict h) hs
  refine ⟨W, hW, hs', ?_⟩
  rw [restrict_value, restrict_value, value_delta e (hW.trans h) (σ.restrict hW) hp]
  exact value_mul_delta _ _ fun t => (Prod.ext_iff.symm.trans (hr t).eq_iff).trans (hp t)

theorem mul_delta_eq_zero {e₂ : M₂.Section N} {e₁ : M₁.Section N}
    (he : ∀ t m, r₂.app t.1 m = e₂.1 t → r₁.app t.1 m ≠ e₁.1 t) :
    (mul r₂ r₁).app N (delta e₂) (delta e₁) = 0 :=
  ext_value fun _ h σ => (value_mul_delta h σ fun t => iff_false_intro fun ht =>
    he ⟨t, h t.2⟩ _ ht.1 ht.2).trans (truthValue_of_not not_false)

/-- For a covering that is contained in the fibre product of two others, the nonzero products of the
members of two frames form a frame. -/
theorem exists_frames (hr : ∀ s, Function.Injective fun m => (r₂.app s m, r₁.app s m))
    (s : S.space) : ∃ (N : Opens S.space) (n₂ n₁ n : ℕ) (e₂ : Fin n₂ → M₂.Section N)
      (e₁ : Fin n₁ → M₁.Section N) (p : Fin n ↪ Fin n₂ × Fin n₁), s ∈ N ∧
        ((M₂.sheaf (functionsSheaf S)).IsFrame fun i => delta (e₂ i)) ∧
        ((M₁.sheaf (functionsSheaf S)).IsFrame fun i => delta (e₁ i)) ∧
        ((M.sheaf (functionsSheaf S)).IsFrame fun k =>
          (mul r₂ r₁).app N (delta (e₂ (p k).1)) (delta (e₁ (p k).2))) ∧
        ∀ q ∉ range p, ∀ t m, r₂.app t.1 m = (e₂ q.1).1 t → r₁.app t.1 m ≠ (e₁ q.2).1 t := by
  obtain ⟨V, hV, n, e, he⟩ := M.exists_sections s
  obtain ⟨V₂, hV₂, n₂, e₂, he₂⟩ := M₂.exists_sections s
  obtain ⟨V₁, hV₁, n₁, e₁, he₁⟩ := M₁.exists_sections s
  have h : V ⊓ (V₂ ⊓ V₁) ≤ V := inf_le_left
  have h₂ : V ⊓ (V₂ ⊓ V₁) ≤ V₂ := inf_le_right.trans inf_le_left
  have h₁ : V ⊓ (V₂ ⊓ V₁) ≤ V₁ := inf_le_right.trans inf_le_right
  have hs : s ∈ V ⊓ (V₂ ⊓ V₁) := ⟨hV, hV₂, hV₁⟩
  choose i W _ hsW hi using fun k => exists_eq_frame he₂ h₂ (r₂.push ((e k).restrict h)) hs
  choose j W' _ hsW' hj using fun k => exists_eq_frame he₁ h₁ (r₁.push ((e k).restrict h)) hs
  let N : Opens S.space := V ⊓ (V₂ ⊓ V₁) ⊓
    ⟨⋂ k, W k ∩ W' k, isOpen_iInter_of_finite fun k => (W k).2.inter (W' k).2⟩
  have hN : N ≤ V ⊓ (V₂ ⊓ V₁) := inf_le_left
  have hs : s ∈ N := ⟨hs, mem_iInter.2 fun k => ⟨hsW k, hsW' k⟩⟩
  have hNW : ∀ k, N ≤ W k := fun k t ht => (mem_iInter.1 ht.2 k).1
  have hNW' : ∀ k, N ≤ W' k := fun k t ht => (mem_iInter.1 ht.2 k).2
  have hi' : ∀ k, r₂.push ((e k).restrict (hN.trans h)) = (e₂ (i k)).restrict (hN.trans h₂) :=
    fun k => congrArg (fun σ => σ.restrict (hNW k)) (hi k)
  have hj' : ∀ k, r₁.push ((e k).restrict (hN.trans h)) = (e₁ (j k)).restrict (hN.trans h₁) :=
    fun k => congrArg (fun σ => σ.restrict (hNW' k)) (hj k)
  have key : ∀ (t : N) k k', r₂.app t.1 ((e k).1 ⟨t, h (hN t.2)⟩) = (e₂ k').1 ⟨t, h₂ (hN t.2)⟩ →
      i k = k' := fun t k k' hk => (he₂ ⟨t, h₂ (hN t.2)⟩).1
    ((congrFun (congrArg Subtype.val (hi' k)) t).symm.trans hk)
  have key' : ∀ (t : N) k k', r₁.app t.1 ((e k).1 ⟨t, h (hN t.2)⟩) = (e₁ k').1 ⟨t, h₁ (hN t.2)⟩ →
      j k = k' := fun t k k' hk => (he₁ ⟨t, h₁ (hN t.2)⟩).1
    ((congrFun (congrArg Subtype.val (hj' k)) t).symm.trans hk)
  refine ⟨N, n₂, n₁, n, fun k => (e₂ k).restrict (hN.trans h₂),
    fun k => (e₁ k).restrict (hN.trans h₁),
    ⟨fun k => (i k, j k), fun k k' hk => (he ⟨s, hV⟩).1 (hr s ?_)⟩, hs,
    isFrame_delta fun t => he₂ ⟨t, h₂ (hN t.2)⟩, isFrame_delta fun t => he₁ ⟨t, h₁ (hN t.2)⟩,
    Eq.mp (congrArg _ (funext fun k => ?_)) (isFrame_delta (e := fun k =>
      (e k).restrict (hN.trans h)) fun t => he ⟨t, h (hN t.2)⟩), fun q hq t m hm hm' => hq ?_⟩
  · have h₂' := (hi' k).trans ((congrArg (fun i => (e₂ i).restrict (hN.trans h₂))
      (congrArg Prod.fst hk)).trans (hi' k').symm)
    have h₁' := (hj' k).trans ((congrArg (fun i => (e₁ i).restrict (hN.trans h₁))
      (congrArg Prod.snd hk)).trans (hj' k').symm)
    exact Prod.ext (congrFun (congrArg Subtype.val h₂') ⟨s, hs⟩)
      (congrFun (congrArg Subtype.val h₁') ⟨s, hs⟩)
  · rw [← mul_delta hr, hi', hj']
    rfl
  · obtain ⟨k, rfl⟩ := (he ⟨t, h (hN t.2)⟩).2 m
    exact ⟨k, Prod.ext (key t k _ hm) (key' t k _ hm')⟩

/-- The functions on a covering that is the fibre product of two others are the tensor product. -/
theorem isTensor_mul (hr : ∀ s, Function.Bijective fun m => (r₂.app s m, r₁.app s m)) :
    (mul r₂ r₁).IsTensor := fun W b => by
  refine (mul r₂ r₁).existsUnique_hom_of_frames b fun s => ?_
  obtain ⟨N, n₂, n₁, n, e₂, e₁, p, hs, he₂, he₁, he, hp⟩ := exists_frames (fun s => (hr s).1) s
  refine ⟨N, Fin n₂, Fin n₁, Fin n, inferInstance, inferInstance, inferInstance, _, _, p, hs, he₂,
    he₁, he, fun q hq => ?_⟩
  obtain ⟨m, hm⟩ := (hr s).2 ((e₂ q.1).1 ⟨s, hs⟩, (e₁ q.2).1 ⟨s, hs⟩)
  exact (hp q hq ⟨s, hs⟩ m (congrArg Prod.fst hm) (congrArg Prod.snd hm)).elim

/-- The functions on a covering that is the fibre product of two others over a third one are the
tensor product over the functions on the third one. -/
theorem isTensorOver_mul {s₂ : Map (.id S) M₂ M₂} {a₂ : Map (.id S) M₂ A} {a₁ : Map (.id S) M₁ A}
    {s₁ : Map (.id S) M₁ M₁} (hs₂ : ∀ s m, s₂.app s m = m) (hs₁ : ∀ s m, s₁.app s m = m)
    (hr : ∀ s, Function.Injective fun m => (r₂.app s m, r₁.app s m))
    (ha : ∀ s m, a₂.app s (r₂.app s m) = a₁.app s (r₁.app s m))
    (ha' : ∀ s m₂ m₁, a₂.app s m₂ = a₁.app s m₁ → ∃ m, r₂.app s m = m₂ ∧ r₁.app s m = m₁) :
    (mul r₂ r₁).IsTensorOver (mul s₂ a₂) (mul a₁ s₁) := by
  have e₂ : ∀ {U : Opens S.space} (σ : M₂.Section U), s₂.push σ = σ := fun σ =>
    Subtype.ext (funext fun t => hs₂ t _)
  have e₁ : ∀ {U : Opens S.space} (σ : M₁.Section U), s₁.push σ = σ := fun σ =>
    Subtype.ext (funext fun t => hs₁ t _)
  refine Bilinear.isTensorOver_of_frames _ _ _ (fun U x a y => ext_value fun V h σ => ?_)
    fun s => ?_
  · have e : a₂.push (r₂.push σ) = a₁.push (r₁.push σ) := Subtype.ext (funext fun t => ha t _)
    change (mulBilinear S).app V ((mulBilinear S).app V (value h (s₂.push (r₂.push σ)) x)
      (value h (a₂.push (r₂.push σ)) a)) (value h (r₁.push σ) y) = (mulBilinear S).app V
        (value h (r₂.push σ) x) ((mulBilinear S).app V (value h (a₁.push (r₁.push σ)) a)
          (value h (s₁.push (r₁.push σ)) y))
    rw [e, e₂, e₁]
    exact mul_assoc (G := S.functions V) _ _ _
  · obtain ⟨N, n₂, n₁, n, b₂, b₁, p, hs, h₂, h₁, h, hp⟩ := exists_frames hr s
    refine ⟨N, Fin n₂, Fin n₁, Fin n, inferInstance, inferInstance, inferInstance, _, _, p, hs, h₂,
      h₁, h, fun q hq => ⟨delta (a₂.push (b₂ q.1)), ?_, mul_delta_eq_zero fun t m hm hm' => ?_⟩⟩
    · have h := mul_delta (r₂ := s₂) (r₁ := a₂) (fun s m m' hm =>
        (hs₂ s m).symm.trans ((congrArg Prod.fst hm).trans (hs₂ s m'))) (b₂ q.1)
      rwa [e₂] at h
    · rw [hs₁] at hm'
      obtain ⟨m', h₂, h₁⟩ := ha' _ _ _ (hm.symm.trans (congrArg _ hm'))
      exact hp q hq t m' h₂ h₁

/-- The functions on a covering with one sheet are free on the constant function one. -/
theorem isFreeOn_unit (h : ∀ s, Subsingleton (M.fibre s)) (σ : M.Section ⊤) :
    (M.sheaf (functionsSheaf S)).IsFreeOn M.unit := fun U => by
  let := S.functionsTopology U
  refine (Homeomorph.mk ⟨_, fun x => (show S.functions U from value le_rfl (σ.restrict le_top) x),
    fun a => ?_, fun x => ext_value fun V h' τ => ?_⟩ ?_ ?_).isHomeomorph
  · exact (mul_one (M := S.functions U) _).trans (S.restrict_refl U a)
  · obtain rfl : σ.restrict le_top = τ := Subtype.ext (funext fun s => Subsingleton.elim _ _)
    exact (mul_one (M := S.functions V) _).trans (restrict_value le_rfl h' _ x)
  · exact ((M.sheaf _).continuous_smul U).comp (continuous_id.prodMk continuous_const)
  · exact continuous_value' le_rfl _

end FurtherTheory.FiniteCovering

end
