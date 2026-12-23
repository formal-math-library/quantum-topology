/-
The skein module of a union of two solid tori is a balanced tensor product.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.TwoTori
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.SolidTorus

/-!
# Balanced tensor products of cyclic modules and the skein module of two solid tori

Let `S` be an algebra, `V = S / J` a cyclic left module and `g` a surjective linear map of `S` that
reverses products.  The tensor product of `V` with itself over the ground ring, divided by the
relations `(k • v) ⊗ w = v ⊗ (g k • w)`, is the quotient of `S` by `J + g J`, where `g k * l` is the
class of `k ⊗ l`.

For the skein algebra of the torus and the skein module of the solid torus this is the formula of
Frohman and Gelca: the skein module of links in a union of two solid tori glued by an integer matrix
of determinant `-1` is the tensor product of the skein modules of the two solid tori over the skein
algebra of the torus.

## Main results

* `FurtherNotions.exists_balancedTensor_equiv`: the algebra.
* `FurtherNotions.IsTorusGluing.exists_balancedTensor_equiv`: the skein module of two solid tori.
* `FurtherNotions.IsTorusGluing.mk_union`: the class of the union of two links.
-/

open Set Function Skein Skein.Lens Skein.QuantumTorus TensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- **Balanced tensor products of cyclic modules.**  Let `c : S → V` be a surjective linear map
whose kernel `J` is a left ideal, and let `g` be a surjective linear map of `S` that fixes the unit
and reverses products.  A module that is the quotient of `S` by `J + g J` is the quotient of `V ⊗ V`
by the relations `c (k x) ⊗ c y = c x ⊗ c (g k y)`, for `k` in a set `T` that spans `S` together
with the unit. -/
theorem exists_balancedTensor_equiv {R S V N : Type*} [CommRing R] [Ring S] [Algebra R S]
    [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N] {c : S →ₗ[R] V} (hc : Surjective c)
    (hJ : ∀ k j, c j = 0 → c (k * j) = 0) {g : S →ₗ[R] S} (hg1 : g 1 = 1)
    (hgm : ∀ x y, g (x * y) = g y * g x) (hgs : Surjective g) {T : Set S}
    (hT : Submodule.span R (insert 1 T) = ⊤) {Φ : S →ₗ[R] N} (hΦ : Surjective Φ)
    (hker : LinearMap.ker Φ = LinearMap.ker c ⊔ (LinearMap.ker c).map g)
    {W : Submodule R (V ⊗[R] V)} (hW : W = Submodule.span R {t | ∃ k ∈ T, ∃ x y,
      t = c (k * x) ⊗ₜ[R] c y - c x ⊗ₜ[R] c (g k * y)}) :
    ∃ e : ((V ⊗[R] V) ⧸ W) ≃ₗ[R] N, ∀ x y, e (W.mkQ (c x ⊗ₜ[R] c y)) = Φ (g x * y) := by
  have hΦ0 (k : S) : Φ k = 0 ↔ k ∈ LinearMap.ker c ⊔ (LinearMap.ker c).map g := by
    rw [← hker, LinearMap.mem_ker]
  -- the product `g x * y` modulo `J + g J` depends on the classes of `x` and `y` alone
  have hr (j : S) (hj : c j = 0) (y : S) : Φ (g j * y) = 0 := by
    obtain ⟨y, rfl⟩ := hgs y
    rw [← hgm, hΦ0]
    exact Submodule.mem_sup_right ⟨_, hJ y j hj, rfl⟩
  have hl (x j : S) (hj : c j = 0) : Φ (x * j) = 0 :=
    (hΦ0 _).2 (Submodule.mem_sup_left (hJ x j hj))
  have key (x y x' y' : S) (h : c x = c x') (h' : c y = c y') : Φ (g x * y) = Φ (g x' * y') := by
    have h1 := hr (x - x') (by rw [map_sub, h, sub_self]) y
    have h2 := hl (g x') (y - y') (by rw [map_sub, h', sub_self])
    rw [map_sub, sub_mul, map_sub, sub_eq_zero] at h1
    rw [mul_sub, map_sub, sub_eq_zero] at h2
    exact h1.trans h2
  obtain ⟨s, hs⟩ := hc.hasRightInverse
  let β : V →ₗ[R] V →ₗ[R] N := LinearMap.mk₂ R (fun v w => Φ (g (s v) * s w))
    (fun v v' w => by
      rw [← map_add, ← add_mul, ← map_add]
      exact key _ _ _ _ (by rw [map_add, hs, hs, hs]) rfl)
    (fun r v w => by
      rw [← map_smul, ← smul_mul_assoc, ← map_smul]
      exact key _ _ _ _ (by rw [map_smul, hs, hs]) rfl)
    (fun v w w' => by
      rw [← map_add, ← mul_add]
      exact key _ _ _ _ rfl (by rw [map_add, hs, hs, hs]))
    (fun r v w => by
      rw [← map_smul, ← mul_smul_comm]
      exact key _ _ _ _ rfl (by rw [map_smul, hs, hs]))
  have hβ (x y : S) : lift β (c x ⊗ₜ c y) = Φ (g x * y) :=
    (lift.tmul _ _).trans (key _ _ _ _ (hs _) (hs _))
  have hle : W ≤ LinearMap.ker (lift β) := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨k, -, x, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hβ, hβ, hgm, mul_assoc, sub_self]
  -- the relations hold for all elements of `S`
  have hrel (k x y : S) : W.mkQ (c (k * x) ⊗ₜ c y) = W.mkQ (c x ⊗ₜ c (g k * y)) := by
    have h : k ∈ Submodule.span R (insert 1 T) := hT ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem k hk =>
      obtain rfl | hk := hk
      · rw [one_mul, hg1, one_mul]
      · rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hW]
        exact Submodule.subset_span ⟨k, hk, x, y, rfl⟩
    | zero => simp
    | add k k' _ _ h h' =>
      rw [add_mul, map_add, add_tmul, map_add, h, h', map_add, add_mul, map_add, tmul_add, map_add]
    | smul r k _ h =>
      rw [smul_mul_assoc, map_smul, ← smul_tmul', map_smul, h, map_smul, smul_mul_assoc, map_smul,
        tmul_smul, map_smul]
  have hone (x y : S) : W.mkQ (c x ⊗ₜ c y) = W.mkQ (c 1 ⊗ₜ c (g x * y)) := by
    rw [← hrel, mul_one]
  refine ⟨LinearEquiv.ofBijective (W.liftQ _ hle) ⟨?_, fun n => ?_⟩, hβ⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, W.mkQ (c 1 ⊗ₜ c k) = t := by
      obtain ⟨t, rfl⟩ := W.mkQ_surjective t
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul v w =>
        obtain ⟨x, rfl⟩ := hc v
        obtain ⟨y, rfl⟩ := hc w
        exact ⟨_, (hone x y).symm⟩
      | add t t' h h' =>
        obtain ⟨k, hk⟩ := h
        obtain ⟨k', hk'⟩ := h'
        exact ⟨k + k', by rw [map_add, tmul_add, map_add, hk, hk', map_add]⟩
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hβ, hg1, one_mul, hΦ0] at ht
    obtain ⟨i, hi, _, ⟨j, hj, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ht
    rw [map_add, tmul_add, map_add, LinearMap.mem_ker.1 hi, tmul_zero, map_zero, zero_add,
      ← mul_one (g j), ← hone, LinearMap.mem_ker.1 hj, zero_tmul, map_zero]
  · obtain ⟨k, rfl⟩ := hΦ n
    exact ⟨W.mkQ (c 1 ⊗ₜ c k), by
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hβ, hg1, one_mul]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {i₁ i₂ : (Circle × ℝ) × ℝ → M}
  {a b p q : ℤ} [T2Space M]

/-- **The skein module of a union of two solid tori** glued by the matrix `(a p; b q)` is the tensor
product of the skein modules of the two solid tori, a curve `(m, n)_T` pushed into the first one
being the curve `(a m + p n, b m + q n)_T` pushed into the second.  The class of `γ ⊗ γ'` is that of
the product of `γ`, carried over by the gluing map, and `γ'`, pushed into the second solid torus. -/
theorem IsTorusGluing.exists_balancedTensor_equiv [SigmaCompactSpace M]
    (h : IsTorusGluing o i₁ i₂ a b p q) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R]
    (A : Rˣ) {W : Submodule R (SolidTorusSkein R A ⊗[R] SolidTorusSkein R A)}
    (hW : W = Submodule.span R {t | ∃ (m n : ℤ) (x y : SolidTorusSkein R A),
      t = (threaded A detForm (m, n) • x) ⊗ₜ[R] y
        - x ⊗ₜ[R] (threaded A detForm (a * m + p * n, b * m + q * n) • y)}) :
    ∃ e : ((SolidTorusSkein R A ⊗[R] SolidTorusSkein R A) ⧸ W) ≃ₗ[R] SkeinModule o R A,
      ∀ γ γ' : SkeinAlgebra Surface.torusOrientation R A,
        e (W.mkQ (SolidTorusSkein.mk R A (torusIdentification R A γ) ⊗ₜ[R]
          SolidTorusSkein.mk R A (torusIdentification R A γ'))) =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell)
          (skeinFlip R A a p b q γ * γ') := by
  obtain ⟨hsurj, hker⟩ := h.symm.surjective_and_ker_map_shell R A hE
  let c : SkeinAlgebra Surface.torusOrientation R A →ₗ[R] SolidTorusSkein R A :=
    solidTorusClass R A ∘ₗ (torusIdentification R A).toLinearMap
  have hcs : Surjective c :=
    (solidTorusClass_surjective R A).comp (torusIdentification R A).surjective
  have hcm (k x : SkeinAlgebra Surface.torusOrientation R A) :
      c (k * x) = torusIdentification R A k • c x :=
    (congrArg (solidTorusClass R A) (map_mul (torusIdentification R A) k x)).trans
      (solidTorusClass_mul R A _ _)
  have hc0 (x : SkeinAlgebra Surface.torusOrientation R A) : c x = 0 ↔ SkeinModule.map
      (thickenedOrientation Surface.torusOrientation) (thickenedOrientation annulusOrientation) R A
        shell x = 0 :=
    (solidTorusClass_eq_zero_iff R A).trans
      (map_shell_eq_zero_iff R A _ (torusIdentification_torusThreaded R A) x).symm
  have hinv (x : SkeinAlgebra Surface.torusOrientation R A) :
      skeinFlip R A a p b q (skeinFlip R A (-q) p b (-a) x) = x := by
    have := map_torusFlip_map_torusFlip R A (det_inverse h.det) x
    rwa [neg_neg, neg_neg] at this
  have hthr (m n : ℤ) : torusIdentification R A (torusThreaded R A (m, n)) =
      threaded A detForm (m, n) := torusIdentification_torusThreaded R A m n
  have hspan : Submodule.span R (insert (1 : SkeinAlgebra Surface.torusOrientation R A)
      (range fun z : ℤ × ℤ => torusThreaded R A z)) = ⊤ := by
    have h1 := congrArg (Submodule.map (torusIdentification R A).symm.toLinearMap)
      (span_threaded_pair R A)
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2
      (torusIdentification R A).symm.surjective, image_insert_eq, ← range_comp] at h1
    rw [← h1]
    congr 2
    · exact (map_one (torusIdentification R A).symm).symm
    · exact congrArg range (funext fun z => ((AlgEquiv.symm_apply_eq _).2 (hthr z.1 z.2).symm).symm)
  exact FurtherNotions.exists_balancedTensor_equiv hcs
    (fun k j hj => by rw [hcm, hj, smul_zero]) (map_torusFlip_one R A h.det)
    (map_torusFlip_mul R A h.det) (fun x => ⟨_, hinv x⟩) hspan hsurj
    (by
      rw [hker]
      congr 1
      · ext x
        exact (hc0 x).symm
      · ext x
        constructor
        · intro hx
          exact ⟨_, (hc0 _).2 hx, hinv x⟩
        · rintro ⟨y, hy, rfl⟩
          have := map_torusFlip_map_torusFlip R A h.det y
          exact (congrArg _ this).trans ((hc0 y).1 hy)) (W := W) (by
      rw [hW]
      congr 1
      ext t
      constructor
      · rintro ⟨m, n, x, y, rfl⟩
        obtain ⟨x, rfl⟩ := hcs x
        obtain ⟨y, rfl⟩ := hcs y
        refine ⟨_, ⟨(m, n), rfl⟩, x, y, ?_⟩
        rw [hcm, hcm, hthr, map_torusFlip_torusThreaded R A h.det, hthr]
      · rintro ⟨_, ⟨⟨m, n⟩, rfl⟩, x, y, rfl⟩
        refine ⟨m, n, c x, c y, ?_⟩
        rw [hcm, hcm, hthr, map_torusFlip_torusThreaded R A h.det, hthr])

/-- A link that lies near the boundaries of the two solid tori is a product of skein elements of the
torus, pushed into the second solid torus. -/
theorem IsTorusGluing.mk_union (h : IsTorusGluing o i₁ i₂ a b p q) (R : Type*) [CommRing R]
    (A : Rˣ) {L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    {L : FramedLink I M} (h₁ : ∀ w ∈ (L₁ : Set ((Circle × Circle) × ℝ)), w.2 < 0)
    (h₂ : ∀ w ∈ (L₂ : Set ((Circle × Circle) × ℝ)), w.2 < 0)
    (hL : (L : Set M) = (i₁ ∘ shell) '' (L₁ : Set ((Circle × Circle) × ℝ)) ∪
      (i₂ ∘ shell) '' (L₂ : Set ((Circle × Circle) × ℝ))) :
    SkeinModule.mk o R A L =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell)
        (skeinFlip R A a p b q
            (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁) *
          SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂) := by
  have hg := contMDiff_torusFlip a p b q
  have hgi := injective_torusFlip h.det
  have hgo := preserves_torusFlip h.det
  have hdis : ∀ x ∈ ((L₁.map (torusFlip a p b q) :
      FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
        Set ((Circle × Circle) × ℝ)), 0 < x.2 := by
    rw [FramedLink.coe_map hg hgi hgo]
    rintro _ ⟨w, hw, rfl⟩
    exact neg_pos.2 (h₁ w hw)
  have hU := FramedLink.coe_union (L := L₁.map (torusFlip a p b q)) (L' := L₂)
    (disjoint_left.2 fun x hx hx' => lt_asymm (hdis x hx) (h₂ x hx'))
  have e : skeinFlip R A a p b q
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁) *
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂ =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A
          ((L₁.map (torusFlip a p b q)).union L₂) := by
    have h0 : (Prod.map id fun t : ℝ => t + 0) = (id : (Circle × Circle) × ℝ → _) :=
      funext fun x => Prod.ext rfl (add_zero _)
    refine (congrArg (· * _) (SkeinModule.map_mk hg hgi hgo L₁)).trans
      (SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height _ R A (c := 0)
        (fun x hx y hy _ => by linarith [hdis x hx, h₂ y hy]) ?_)
    rw [hU, h0, image_id]
  rw [e]
  refine (SkeinModule.map_mk_of_coe_eq (h.contMDiff₂.comp contMDiff_shell)
    (h.injective₂.comp injective_shell) h.symm.preserves_comp_shell ?_).symm
  rw [hL, hU, FramedLink.coe_map hg hgi hgo, image_union, image_image]
  exact congrArg (· ∪ _) (image_congr fun w _ => h.glue w)

end FurtherNotions

end
