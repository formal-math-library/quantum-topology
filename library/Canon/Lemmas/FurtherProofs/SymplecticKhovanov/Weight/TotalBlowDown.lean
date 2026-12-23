/-
The first row as a blow-down of the target times planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductTarget
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowBlowDown

/-!
# The total space as a blow-up

The total space of the discs with poles is the product of the target, some planes and a pair of
planes.  As the first row of the matrices blows the target down, the first row together with the
coordinates of the planes blows the total space down.

## Main definitions

* `SeidelSmith.withPlanes N r`: a map together with the coordinates of the planes.

## Main results

* `SeidelSmith.IsBlowDownMap.prodMap`: products of blow-downs with other manifolds.
* `SymplecticKhovanov.IsFirstRow.exists_blowDown`: the blow-down of the total space.
-/

open Function HeegaardFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Product

variable {d n : ℕ} {X B : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {F F' : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F'] {r : X → F} {σ : B → F'}

/-- The derivative of a product of maps for the joined charts. -/
theorem derivAt_prodMap_joined (hr : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ r)
    (hσ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F') ∞ σ) (p : X × B) (v : Fin d → ℂ) (t : Fin n → ℂ) :
    derivAt (Prod.map r σ) p (joinEquiv d n (v, t)) = (derivAt r p.1 v, derivAt σ p.2 t) := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact (derivAt_prodMk ((hr.comp (contMDiff_fst.comp contMDiff_ofJoined)).mdifferentiableAt hne)
      ((hσ.comp (contMDiff_snd.comp contMDiff_ofJoined)).mdifferentiableAt hne) _).trans
      (congrArg₂ Prod.mk (derivAt_comp_fst v t (hr.mdifferentiableAt hne))
        (derivAt_comp_snd v t (hσ.mdifferentiableAt hne)))

/-- A blow-down times another manifold. -/
theorem IsBlowDownMap.prodMap [FiniteDimensional ℂ F] [FiniteDimensional ℂ F'] {O : Set X}
    {f : X → ℂ} {e : X} {α β : F → ℂ} {V : Set F} (h : IsBlowDownMap (d := d) O f e r α β V)
    (hF' : Module.finrank ℂ F' = n) (hσ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F') ∞ σ)
    (hi : Injective σ) (hd : ∀ b, Injective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F') σ b)) {b : B}
    {V' : Set F'} (hV' : V' ∈ 𝓝 (σ b)) (hσV' : V' ⊆ range σ) :
    IsBlowDownMap (d := d + n) (Prod.fst ⁻¹' O) (f ∘ Prod.fst) (e, b) (Prod.map r σ) (α ∘ Prod.fst)
      (β ∘ Prod.fst) (V ×ˢ V') where
  finrank_eq := by rw [Module.finrank_prod, h.finrank_eq, hF']
  contMDiff := contMDiff_prodMap_joined h.contMDiff hσ
  contDiff_fst := h.contDiff_fst.comp _root_.contDiff_fst
  contDiff_snd := h.contDiff_snd.comp _root_.contDiff_fst
  exists_mul_ne := by
    obtain ⟨u, v, huv⟩ := h.exists_mul_ne
    have hd : ∀ {γ : F → ℂ}, ContDiff ℂ ω γ → ∀ u : F,
        fderiv ℂ (γ ∘ Prod.fst) (r e, σ b) (u, 0) = fderiv ℂ γ (r e) u := fun hγ u => by
      rw [fderiv_comp _ (hγ.differentiable (by simp) _) differentiableAt_fst, fderiv_fst]
      rfl
    refine ⟨(u, 0), (v, 0), ?_⟩
    change fderiv ℂ (β ∘ Prod.fst) (r e, σ b) _ * fderiv ℂ (α ∘ Prod.fst) (r e, σ b) _ ≠
      fderiv ℂ (α ∘ Prod.fst) (r e, σ b) _ * fderiv ℂ (β ∘ Prod.fst) (r e, σ b) _
    rwa [hd h.contDiff_fst, hd h.contDiff_fst, hd h.contDiff_snd, hd h.contDiff_snd]
  eq_zero := h.eq_zero
  mem_nhds := prod_mem_nhds h.mem_nhds hV'
  exists_eq := fun w hw h0 =>
    let ⟨x, hx⟩ := h.exists_eq w.1 hw.1 h0
    let ⟨y, hy⟩ := hσV' hw.2
    ⟨(x, y), Prod.ext hx hy⟩
  eq_of_eq := fun x y hx h0 hxy => Prod.ext
    (h.eq_of_eq x.1 y.1 hx.1 h0 (congrArg Prod.fst hxy)) (hi (congrArg Prod.snd hxy))
  eq_zero_of_derivAt := fun x hx h0 w hw => by
    obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d n).surjective w
    have h1 := (derivAt_prodMap_joined h.contMDiff hσ x v t).symm.trans hw
    rw [h.eq_zero_of_derivAt x.1 hx.1 h0 v (congrArg Prod.fst h1),
      hd x.2 ((congrArg Prod.snd h1).trans (map_zero (derivAt σ x.2)).symm)]
    exact map_zero (joinEquiv d n)
  mem_of_ne_zero := fun x => h.mem_of_ne_zero x.1
  mul_eq := fun x => h.mul_eq x.1
  exists_slope := by
    obtain ⟨c, W, hW, heW, hc, hker⟩ := h.exists_slope
    refine ⟨c ∘ Prod.fst, Prod.fst ⁻¹' W, hW.preimage continuous_fst, heW, fun x hx =>
      ⟨(hc x.1 hx).1.comp x (contMDiff_fst.comp contMDiff_ofJoined x), (hc x.1 hx).2⟩,
        fun w hw hw' => ?_⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d n).surjective w
    have h1 := (derivAt_prodMap_joined h.contMDiff hσ (e, b) v t).symm.trans hw
    have h2 := (derivAt_comp_fst v t ((hc e heW).1.mdifferentiableAt (by simp))).symm.trans hw'
    rw [hker v (congrArg Prod.fst h1) h2,
      hd b ((congrArg Prod.snd h1).trans (map_zero (derivAt σ b)).symm)]
    exact map_zero (joinEquiv d n)

end Product

variable (N : ℕ) {d : ℕ} {X F : Type*}

/-- A map times the coordinates of planes. -/
def withPlanes (r : X → F) :
    (X × (Fin N → ℂ)) × PlanePair → (F × (Fin N → ℂ)) × (Fin 1 → ℂ) × (Fin 1 → ℂ) :=
  Prod.map (Prod.map r id) (Prod.map Subtype.val Subtype.val)

variable {N} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {r : X → F}

/-- The derivative of the coordinate of a punctured plane. -/
theorem derivAt_val (ζ : puncturedPlane) (v : Fin 1 → ℂ) :
    derivAt (Subtype.val : puncturedPlane → Fin 1 → ℂ) ζ v = v :=
  congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ => L v)
    (FarFloer.Sutured.mfderiv_opens_val (E := Fin 1 → ℂ) puncturedPlane ζ)

/-- A blow-down times planes. -/
theorem IsBlowDownMap.withPlanes [FiniteDimensional ℂ F] {O : Set X} {f : X → ℂ} {e : X}
    {α β : F → ℂ} {V : Set F} (h : IsBlowDownMap (d := d) O f e r α β V) (z : Fin N → ℂ)
    (ζ : PlanePair) {U : Set PlanePair} (hU : U ∈ 𝓝 ζ) :
    IsBlowDownMap (d := d + N + (1 + 1)) (Prod.fst ⁻¹' (Prod.fst ⁻¹' O)) ((f ∘ Prod.fst) ∘ Prod.fst)
      ((e, z), ζ) (withPlanes N r) ((α ∘ Prod.fst) ∘ Prod.fst) ((β ∘ Prod.fst) ∘ Prod.fst)
        ((V ×ˢ univ) ×ˢ (Prod.map Subtype.val Subtype.val '' U)) := by
  have h1 : IsBlowDownMap (d := d + N) _ _ (e, z) _ _ _ _ := h.prodMap (σ := id)
    (Module.finrank_fin_fun ℂ) contMDiff_id injective_id (fun b => by
      rw [mfderiv_id]
      exact injective_id) Filter.univ_mem (by rw [range_id])
  have hv : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (Subtype.val : puncturedPlane → _) :=
    contMDiff_subtype_val
  have hv' : ∀ ζ, Injective (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      (Subtype.val : puncturedPlane → _) ζ) := fun ζ v w hvw =>
    (derivAt_val ζ v).symm.trans (hvw.trans (derivAt_val ζ w))
  refine h1.prodMap (by simp) (contMDiff_prodMap_joined hv hv)
    (Subtype.val_injective.prodMap Subtype.val_injective)
    (injective_mfderiv_prodMap_joined hv hv hv' hv')
      ((puncturedPlane.isOpenEmbedding'.prodMap
        puncturedPlane.isOpenEmbedding').isOpenMap.image_mem_nhds hU) (image_subset_range _ _)

/-- A holomorphic map times planes is holomorphic. -/
theorem derivAt_withPlanes_smul (hr : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ r)
    {q : (X × (Fin N → ℂ)) × PlanePair}
    (h : ∀ v : Fin d → ℂ, derivAt r q.1.1 (Complex.I • v) = Complex.I • derivAt r q.1.1 v)
    (w : Fin (d + N + (1 + 1)) → ℂ) :
    derivAt (withPlanes N r) q (Complex.I • w) = Complex.I • derivAt (withPlanes N r) q w := by
  have hv : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (Subtype.val : puncturedPlane → _) :=
    contMDiff_subtype_val
  have hi : ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) ∞ (id : (Fin N → ℂ) → _) := contMDiff_id
  have key : ∀ (v : Fin d → ℂ) (t : Fin N → ℂ) (a b : Fin 1 → ℂ),
      derivAt (withPlanes N r) q (joinEquiv _ _ (joinEquiv _ _ (v, t), joinEquiv _ _ (a, b))) =
        ((derivAt r q.1.1 v, t), (a, b)) := fun v t a b => by
    refine (derivAt_prodMap_joined (contMDiff_prodMap_joined hr hi) (contMDiff_prodMap_joined hv hv)
      q _ _).trans (congrArg₂ Prod.mk ((derivAt_prodMap_joined hr hi q.1 v t).trans ?_)
        ((derivAt_prodMap_joined hv hv q.2 a b).trans
          (congrArg₂ Prod.mk (derivAt_val _ a) (derivAt_val _ b))))
    exact congrArg (Prod.mk _) (congrArg (fun L : (Fin N → ℂ) →L[ℝ] Fin N → ℂ => L t) mfderiv_id)
  obtain ⟨⟨w, w'⟩, rfl⟩ := (joinEquiv _ _).surjective w
  obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv _ _).surjective w
  obtain ⟨⟨a, b⟩, rfl⟩ := (joinEquiv _ _).surjective w'
  rw [← joinEquiv_smul, Prod.smul_mk, ← joinEquiv_smul, Prod.smul_mk, ← joinEquiv_smul,
    Prod.smul_mk, key, key, h]
  rfl

end SeidelSmith

namespace SymplecticKhovanov

open EmbeddedKahler FurtherProofs.SeidelSmith SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {n N : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)
  (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)

include hr h hι hκ

/-- The first row and the planes are holomorphic for the complex structure of the total space. -/
theorem IsFirstRow.derivAt_withPlanes {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (q : (X × (Fin N → ℂ)) × PlanePair) (v : Fin (2 * n + N + (1 + 1)) → ℂ) :
    derivAt (withPlanes N r) q (complexStructurePath (d := 2 * n + N + (1 + 1)) _ s q v) =
      Complex.I • derivAt (withPlanes N r) q v :=
  derivAt_withPlanes_smul hr.contMDiff (hr.derivAt_complexStructurePath h hι hκ hs q.1.1) v

/-- **The first row blows the total space down** near the points where its resultant has a simple
zero, if it is holomorphic over a part `U` of the planes. -/
theorem IsFirstRow.exists_blowDown [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] (hn : n ≠ 0)
    {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {e : (X × (Fin N → ℂ)) × PlanePair} {x : M}
    (hxe : j x = e.1.1) (hx : rowResultant (ι x) = 0)
    (hx' : derivAt (E := Fin (2 * n) → ℂ) (fun x => rowResultant (ι x)) x ≠ 0) {U : Set PlanePair}
    (hU : U ∈ 𝓝 e.2)
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    {S : Set ℝ} (hA : ∀ s ∈ S, ∀ q, q.2 ∈ U → ∀ v : Fin (2 * n + N + (1 + 1)) → ℂ,
      derivAt (withPlanes N r) q (A s q v) = Complex.I • derivAt (withPlanes N r) q v) :
    ∃ B : BlowDown A (Prod.fst ⁻¹' (Prod.fst ⁻¹' range i))
      (fun q => extend i (fun z => poleFunction n (κ z)) 0 q.1.1) e
        (((Fin 2 → Fin n → ℂ) × (Fin N → ℂ)) × (Fin 1 → ℂ) × (Fin 1 → ℂ)),
      B.times = S ∧ (∀ q, B.fst (B.toFun q) = coeffResultant (r q.1.1)) ∧
        ∃ V ∈ 𝓝 (withPlanes N r e), withPlanes N r ⁻¹' V ⊆ B.source := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨⟨e, z⟩, ζ⟩ := e
  obtain rfl : j x = e := hxe
  refine ((hr.isBlowDownMap h hι hκ hμ hY hZ hx hx').withPlanes z ζ hU).exists_blowDown
    fun s hs q hq v => hA s hs q ?_ v
  obtain ⟨ζ, hζ, hζq⟩ := hq.2
  have hζ' : ζ = q.2 := Subtype.val_injective.prodMap Subtype.val_injective hζq
  exact hζ' ▸ hζ

end SymplecticKhovanov
