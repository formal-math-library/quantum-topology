/-
Vacua modular functors exchange the two points of a glueing by scalars.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.DualWeight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.ExchangeScalars
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Plumbed
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.SewingElements

/-!
# The exchange scalars of a vacua modular functor

Sewing elements of `μ` and `μ̂` with the factors exchanged are a multiple of those of `μ̂` and `μ`.
So a section sewn along glueing data is sewn along the exchanged data from the same sections up to
these scalars, and as sewing isomorphisms are unique, the two glueing isomorphisms of a vacua
modular functor differ by them.

## Main definitions

* `FurtherNotions.IsSewingExchange`: the scalars of a family of sewing elements.

## Main results

* `FurtherNotions.exists_isSewingExchange`: these scalars exist.
* `FurtherNotions.hasExchangeScalars_of_isSewnNear`: their inverses are those of the functor.
* `FurtherNotions.exists_hasExchangeScalars`: the exchange scalars of a vacua modular functor.
-/

open BordismB BordismB.MarkedSurface CategoryTheory CFT Filter FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold TensorProduct Topology

noncomputable section

namespace FurtherNotions

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

section Scalars

/-- Sewing elements stay so when the second module is replaced by an equal one. -/
theorem isSewingElements_cast {w v v' : Weight N K} (e : v = v')
    {γ : ℤ → slModule hN w ⊗[ℂ] slModule hN v} (h : IsSewingElements hN w v γ) :
    IsSewingElements hN w v' fun d => (moduleCast hN e).toLinearMap.lTensor _ (γ d) := by
  subst e
  have hid : ∀ d, (moduleCast hN (rfl : v = v)).toLinearMap.lTensor (slModule hN w) (γ d) = γ d :=
    fun d => LinearMap.congr_fun (LinearMap.lTensor_id _ _) (γ d)
  simpa only [hid] using h

/-- Sewing elements of the modules of two dual labels are unique up to a scalar. -/
theorem exists_eq_smul_of_dual_eq {a b : LevelLabel hN K} (hab : LabelSet.dual b = a)
    {γ γ' : ℤ → slModule hN b.weight ⊗[ℂ] slModule hN a.weight}
    (h : IsSewingElements hN b.weight a.weight γ) (h' : IsSewingElements hN b.weight a.weight γ') :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ d, γ' d = r • γ d := by
  subst hab
  exact h.exists_eq_smul h'

/-- The sewing elements of equal labels agree. -/
theorem rTensor_lTensor_sewingFamily (γ : SewingFamily hN K) {a a' : LevelLabel hN K} (h : a' = a)
    (e : a'.weight = a.weight) (e' : (LabelSet.dual a').weight = (LabelSet.dual a).weight) (d : ℤ) :
    (moduleCast hN e).toLinearMap.rTensor _ ((moduleCast hN e').toLinearMap.lTensor _ (γ a' d)) =
      γ a d := by
  subst h
  exact (LinearMap.congr_fun (LinearMap.rTensor_id _ _) _).trans
    (LinearMap.congr_fun (LinearMap.lTensor_id _ _) _)

/-- Exchanging the factors of the sewing elements of each label `μ` gives `r μ` times the sewing
elements of `μ̂`. -/
def IsSewingExchange (γ : SewingFamily hN K) (r : LevelLabel hN K → ℂ) : Prop :=
  ∀ μ d, TensorProduct.comm ℂ _ _ (γ μ d) = r μ • (moduleCast hN
    (congrArg LevelLabel.weight (LabelSet.dual_dual μ))).toLinearMap.lTensor _
      (γ (LabelSet.dual μ) d)

/-- **Sewing elements have exchange scalars**, inverse to each other for dual labels. -/
theorem exists_isSewingExchange {γ : SewingFamily hN K}
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a)) :
    ∃ r : LevelLabel hN K → ℂ, (∀ μ, r μ ≠ 0) ∧ (∀ μ, r μ * r (LabelSet.dual μ) = 1) ∧
      IsSewingExchange γ r := by
  choose r hr0 hr using fun μ => exists_eq_smul_of_dual_eq (LabelSet.dual_dual μ)
    (isSewingElements_cast (congrArg LevelLabel.weight (LabelSet.dual_dual μ))
      (hγ (LabelSet.dual μ))) (isSewingElements_comm (hγ μ))
  refine ⟨r, hr0, fun μ => ?_, hr⟩
  have h := congrArg (TensorProduct.comm ℂ _ _) (hr μ 0)
  rw [map_smul, ← LinearMap.rTensor_comm, hr (LabelSet.dual μ), map_smul, smul_smul,
    rTensor_lTensor_sewingFamily γ (LabelSet.dual_dual μ)] at h
  refine smul_left_injective ℂ (hγ μ).2.1 (h.symm.trans ?_)
  exact (TensorProduct.comm_comm _ _ _ _).trans (one_smul ℂ _).symm

end Scalars

section Tensors

/-- A pair of vectors put at two indices does not depend on their order. -/
theorem insertPair_comm {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℂ (H i)] {i j : ι} (hij : i ≠ j) (hji : j ≠ i) (u : ∀ k, H k)
    (t : H i ⊗[ℂ] H j) :
    insertPair hji u (TensorProduct.comm ℂ _ _ t) = insertPair hij u t := by
  induction t with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => exact congrArg (PiTensorProduct.tprod ℂ) (Function.update_comm hji b a u)

variable {S : MarkedSurface} {p q : S.points} {m : ℕ}

/-- A tensor of the modules of the labels of `p` and `q`, put there into the pure tensor of `u`. -/
def pairTensor (hpq : p ≠ q) {L : S.points → LevelLabel hN K} {a b : LevelLabel hN K}
    (hp : L p = a) (hq : L q = b) (g : slModule hN a.weight ⊗[ℂ] slModule hN b.weight)
    (u : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) i)) :
    StateSpace hN (labelWeight (Labeled.mk S L)) m :=
  haveI := Classical.decEq (PointIndex S m)
  insertPair (fun h => hpq (Sum.inl_injective h)) u
    (TensorProduct.map
      (moduleCast hN (w' := pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) (Sum.inl p))
        (congrArg LevelLabel.weight hp.symm)).toLinearMap
      (moduleCast hN (w' := pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) (Sum.inl q))
        (congrArg LevelLabel.weight hq.symm)).toLinearMap g)

/-- The pair may be put in in the other order. -/
theorem pairTensor_comm (hpq : p ≠ q) (hqp : q ≠ p) {L : S.points → LevelLabel hN K}
    {a b : LevelLabel hN K} (hp : L p = a) (hq : L q = b)
    (g : slModule hN a.weight ⊗[ℂ] slModule hN b.weight)
    (u : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) i)) :
    pairTensor hqp hq hp (TensorProduct.comm ℂ _ _ g) u = pairTensor hpq hp hq g u :=
  letI := Classical.decEq (PointIndex S m)
  (congrArg _ (TensorProduct.map_comm _ _ _)).trans
    (insertPair_comm (fun h => hpq (Sum.inl_injective h)) _ u _)

/-- A multiple of the pair gives this multiple of the tensor. -/
theorem pairTensor_smul (hpq : p ≠ q) {L : S.points → LevelLabel hN K} {a b : LevelLabel hN K}
    (hp : L p = a) (hq : L q = b) (r : ℂ) (g : slModule hN a.weight ⊗[ℂ] slModule hN b.weight)
    (u : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) i)) :
    pairTensor hpq hp hq (r • g) u = r • pairTensor hpq hp hq g u :=
  (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)

/-- The second module may be replaced by an equal one. -/
theorem pairTensor_cast (hpq : p ≠ q) {L : S.points → LevelLabel hN K} {a b b' : LevelLabel hN K}
    (hp : L p = a) (hq : L q = b) (e : b' = b) (e' : b'.weight = b.weight)
    (g : slModule hN a.weight ⊗[ℂ] slModule hN b'.weight)
    (u : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) i)) :
    pairTensor hpq hp hq ((moduleCast hN e').toLinearMap.lTensor _ g) u =
      pairTensor hpq hp (hq.trans e.symm) g u := by
  subst e
  exact congrArg (fun g => pairTensor hpq hp hq g u)
    (LinearMap.congr_fun (LinearMap.lTensor_id _ _) g)

/-- The identity morphism between equal labellings does not change the values of sections. -/
theorem apply_map_pairTensor {V : BordismB.ModularFunctor (LevelLabel hN K)}
    (e : SectionIdentification V) (hpq : p ≠ q) {L L' : S.points → LevelLabel hN K} (hL : L' = L)
    (ι : Labeled.mk S L' ⟶ Labeled.mk S L) (hι : ι.toMorphism = Morphism.id S)
    (y : V.obj (Labeled.mk S L')) (c : PointedCurve S m) {a b : LevelLabel hN K}
    (hp : L p = a) (hq : L q = b) (hp' : L' p = a) (hq' : L' q = b)
    (g : slModule hN a.weight ⊗[ℂ] slModule hN b.weight)
    {u : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) i)}
    {u' : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L')) i)}
    (hu : HEq u' u) :
    (e _ (V.map ι y)).1 m c (pairTensor hpq hp hq g u) =
      (e _ y).1 m c (pairTensor hpq hp' hq' g u') := by
  subst hL
  obtain rfl := eq_of_heq hu
  have hid : ι = 𝟙 _ := Labeled.Hom.ext hι
  rw [hid, V.map_id]
  rfl

end Tensors

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
  {G : S.Glueing p q c S'} {G' : S.Glueing q p c' S'} {m : ℕ}

/-- A vector at a marked point does not depend on the name of the labelling. -/
theorem moduleCast_inl_eq {L L' : S.points → LevelLabel hN K} (hL : L' = L)
    {u : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) i)}
    {u' : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L')) i)}
    (hu : HEq u' u) {x : S.points} {w : Weight N K} (e : (L x).weight = w)
    (e' : (L' x).weight = w) :
    moduleCast hN e' (u' (Sum.inl x)) = moduleCast hN e (u (Sum.inl x)) := by
  subst hL
  obtain rfl := eq_of_heq hu
  rfl

/-- A vector at a further point does not depend on the name of the labelling. -/
theorem apply_inr_eq {L L' : S.points → LevelLabel hN K} (hL : L' = L)
    {u : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L)) i)}
    {u' : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S L')) i)}
    (hu : HEq u' u) (k : Fin m) : u' (Sum.inr k) = u (Sum.inr k) := by
  subst hL
  obtain rfl := eq_of_heq hu
  rfl

/-- **Forms sewn along exchanged glueing data** are sewn along the glueing data themselves, from the
same sections divided by the exchange scalars. -/
theorem IsExchangedGlueing.isSewnAt (h : IsExchangedGlueing G G')
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (e : SectionIdentification V)
    {γ : SewingFamily hN K} {r : LevelLabel hN K → ℂ} (hr0 : ∀ μ, r μ ≠ 0)
    (hr : IsSewingExchange γ r)
    {C : PointedCurve S m} (hC : C.IsAdapted c) {f : ℂ → ℂ} {t : ℝ}
    {l : S'.points → LevelLabel hN K} {Φ : FormFamily hN (labelWeight (Labeled.mk S' l))}
    {y : ∀ ν, V.obj (Labeled.mk S (G'.label l ν))}
    (H : IsSewnAt G' γ f t l C Φ fun ν => (e _ (y ν)).1)
    (ι : ∀ μ, Labeled.mk S (G'.label l (LabelSet.dual μ)) ⟶ Labeled.mk S (G.label l μ))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id S) :
    IsSewnAt G γ f t l C Φ fun μ =>
      (e _ ((r μ)⁻¹ • V.map (ι μ) (y (LabelSet.dual μ)))).1 := by
  intro C' hC' u' u hu hk
  have hlab : ∀ ν, G'.label l ν = G.label l (LabelSet.dual ν) := fun ν => by
    rw [← h.label_eq, LabelSet.dual_dual]
  choose v hv using fun ν => show ∃ v : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk S (G'.label l ν))) i),
      HEq v (u (LabelSet.dual ν)) by
    rw [hlab ν]
    exact ⟨_, HEq.rfl⟩
  have hcomp : ∀ ν (y : S'.points) (x : S.points) (hx : G'.collapse y = x),
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G'.label_collapse l ν y x hx)) (v ν (Sum.inl x)) =
          u' (Sum.inl y) := fun ν y x hx => by
    have hx' : G.collapse y = x := (h.2.2 y ((G.mem_points_iff y).1 y.2).1).symm.trans hx
    exact (moduleCast_inl_eq (hlab ν) (hv ν) _ _).trans (hu (LabelSet.dual ν) y x hx')
  have H' := H C' (h.isPlumbed hC hC') u' v hcomp
    fun ν k => (apply_inr_eq (hlab ν) (hv ν) k).trans (hk _ k)
  let σ : LevelLabel hN K × ℕ ≃ LevelLabel hN K × ℕ :=
    (Function.Involutive.toPerm LabelSet.dual LabelSet.dual_dual).prodCongr (Equiv.refl ℕ)
  refine (σ.hasSum_iff.2 H').congr_fun fun ⟨μ, d⟩ => ?_
  have hpq := G.isGlueingMap.1
  have hT : sewingTensor G γ l μ d (u μ) =
      r μ • pairTensor hpq.symm (G.label_right l μ)
        ((G.label_left l μ).trans (LabelSet.dual_dual μ).symm) (γ (LabelSet.dual μ) d) (u μ) := by
    refine (pairTensor_comm hpq hpq.symm (G.label_left l μ) (G.label_right l μ) (γ μ d)
      (u μ)).symm.trans ?_
    rw [hr, pairTensor_smul, pairTensor_cast _ _ _ (LabelSet.dual_dual μ)]
  have hval := apply_map_pairTensor e hpq.symm (h.label_eq l μ) (ι μ) (hι μ) (y (LabelSet.dual μ)) C
    (G.label_right l μ) ((G.label_left l μ).trans (LabelSet.dual_dual μ).symm)
    (G'.label_left l (LabelSet.dual μ)) (G'.label_right l (LabelSet.dual μ))
    (γ (LabelSet.dual μ) d) ((hv (LabelSet.dual μ)).trans (congr_arg_heq u (LabelSet.dual_dual μ)))
  show sewingCoefficient f μ.weight t d *
      (e _ ((r μ)⁻¹ • V.map (ι μ) (y (LabelSet.dual μ)))).1 m C (sewingTensor G γ l μ d (u μ)) =
    sewingCoefficient f (LabelSet.dual μ).weight t d * (e _ (y (LabelSet.dual μ))).1 m C
      (sewingTensor G' γ l (LabelSet.dual μ) d (v (LabelSet.dual μ)))
  rw [sewingCoefficient, sewingCoefficient, conformalWeight_dual, hT, map_smul, map_smul]
  refine congrArg _ (Eq.trans ?_ hval)
  show r μ • ((r μ)⁻¹ • (e _ (V.map (ι μ) (y (LabelSet.dual μ)))).1 m C _) = _
  rw [smul_smul, mul_inv_cancel₀ (hr0 μ), one_smul]

/-- **The exchange scalars of a functor whose glueing is sewing** are the inverses of those of the
sewing elements. -/
theorem hasExchangeScalars_of_isSewnNear {W : BordismB.ModularFunctor (LevelLabel hN K)}
    {e : SectionIdentification W} {γ : SewingFamily hN K}
    (hsew : ∀ (S S' : MarkedSurface) (p q : S.points)
      (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (G : S.Glueing p q c S') (m : ℕ) (C : PointedCurve S m), C.IsAdapted c →
        IsSewnNear G γ C (fun i : Σ l, W.obj (Labeled.mk S' l) => i.1)
          (fun i => (e _ i.2).1) fun i μ => (e _ (W.glueIso G i.1 i.2 μ)).1)
    {r : LevelLabel hN K → ℂ} (hr0 : ∀ μ, r μ ≠ 0) (hr : IsSewingExchange γ r) :
    HasExchangeScalars W fun μ => (r μ)⁻¹ := by
  intro S S' p q c c' G G' h l μ ι hι x
  obtain ⟨m, C, hC, hp⟩ := PointedCurve.exists_isAdapted G
  let j : ∀ (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K),
      Labeled.mk S (G'.label l (LabelSet.dual μ)) ⟶ Labeled.mk S (G.label l μ) := fun l μ =>
    ⟨Morphism.id S, h.label_eq l μ ▸ Morphism.preservesLabels_id S (G'.label l (LabelSet.dual μ))⟩
  -- the components for the exchanged order, carried to the labels of the first one
  let Z : ∀ i : Σ l, W.obj (Labeled.mk S' l), ∀ μ, W.obj (Labeled.mk S (G.label i.1 μ)) :=
    fun i μ => (r μ)⁻¹ • W.map (j i.1 μ) (W.glueIso G' i.1 i.2 (LabelSet.dual μ))
  have h₁ := (isSewingNear_sectionGlueing (hsew S S' p q c G m C hC)).symm_isSewnNear
  have h₂ := hsew S S' q p c' G' m C (h.isAdapted_iff.2 hC)
  have h₃ : IsSewnNear G γ C (fun i : Σ l, W.obj (Labeled.mk S' l) => i.1)
      (fun i => (e _ i.2).1) fun i μ => (e (Labeled.mk S (G.label i.1 μ)) (Z i μ)).1 := by
    obtain ⟨f, hf, hev⟩ := h₂
    exact ⟨f, hf, hev.mono fun t ht i => h.isSewnAt e hr0 hr hC (ht i) (j i.1) fun _ => rfl⟩
  have h₄ : IsSewnNear G γ C (fun i : Σ l, W.obj (Labeled.mk S' l) => i.1)
      (fun i => ((sectionGlueing e G i.1).symm fun μ => e _ (Z i μ)).1)
      fun i μ => (e (Labeled.mk S (G.label i.1 μ)) (Z i μ)).1 := by
    obtain ⟨f, hf, hev⟩ := h₁
    let P : ∀ i : Σ l, W.obj (Labeled.mk S' l), Σ l : S'.points → LevelLabel hN K,
        ∀ μ, sectionSpace (Labeled.mk S (G.label l μ)) := fun i => ⟨i.1, fun μ => e _ (Z i μ)⟩
    exact ⟨f, hf, hev.mono fun t ht i => ht (P i)⟩
  have key := IsSewnNear.eq_of_injective (PointedCurve.eventually_exists_isPlumbed G C hC hp)
    (fun i d _ h0 => section_eq_of_apply_eq (c := d) (Φ' := 0) h0) h₃ h₄
  have hZ : W.glueIso G l x μ = Z ⟨l, x⟩ μ := (e _).injective <|
    (sectionGlueing_apply e G l x μ).symm.trans
      (congrFun ((LinearEquiv.eq_symm_apply _).1 (congrFun key ⟨l, x⟩)) μ)
  have hid : j l μ ≫ ι = 𝟙 _ := Labeled.Hom.ext (by
    show ι.toMorphism.comp (Morphism.id S) = _
    rw [hι]
    exact Morphism.comp_id _)
  rw [hZ]
  refine ((W.map ι).hom.hom.map_smul _ _).trans (congrArg ((r μ)⁻¹ • ·) ?_)
  show (W.map (j l μ) ≫ W.map ι) (W.glueIso G' l x (LabelSet.dual μ)) = _
  rw [← W.map_comp, hid, W.map_id]
  rfl

/-- **Vacua modular functors have exchange scalars**: for each label a non-zero number, inverse to
that of the dual label. -/
theorem exists_hasExchangeScalars {W : BordismB.ModularFunctor (LevelLabel hN K)}
    (hW : IsVacuaModularFunctor W) :
    ∃ r : LevelLabel hN K → ℂ, (∀ μ, r μ ≠ 0) ∧ (∀ μ, r μ * r (LabelSet.dual μ) = 1) ∧
      HasExchangeScalars W r := by
  obtain ⟨e, -, -, γ, hγ, hsew⟩ := hW
  obtain ⟨r, hr0, hr1, hr⟩ := exists_isSewingExchange hγ
  exact ⟨fun μ => (r μ)⁻¹, fun μ => inv_ne_zero (hr0 μ), fun μ => by rw [← mul_inv, hr1, inv_one],
    hasExchangeScalars_of_isSewnNear hsew hr0 hr⟩

end FurtherNotions

end
