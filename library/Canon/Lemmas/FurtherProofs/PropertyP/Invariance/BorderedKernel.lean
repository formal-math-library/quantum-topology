/-
Oriented kernels of operators with a time and with finitely many further unknowns and conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ConditionOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.OrientedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Oriented kernels of operators with conditions

Let `L : ℝ × E → F` be the linearisation of a path of equations, and let `l x + m w = 0` be
conditions with further unknowns `w`.  If together they are onto with a kernel of dimension one, the
orientation of this kernel only depends on the restriction of `l` to the kernel of `L`, and it does
not change if the conditions are multiplied by isomorphisms which are connected to the identity.

## Main definition

* `FurtherProofs.PropertyP.pathBorder L l m`: the operator with the conditions.

## Main results

* `Invariance.isRegular_pathBorder`: conditions which are onto with a kernel of dimension one.
* `Invariance.IsPositive.of_isPreconnected`: orientations along connected families of operators.
* `Invariance.IsRegular.pathBorder_congr`, `Invariance.IsPositive.pathBorder_congr`: other
  extensions of the conditions.
* `Invariance.IsPositive.pathBorder_comp`: multiplied conditions.
* `Invariance.IsPositive.pathBorder_map`: carried along by complex linear isomorphisms.
-/

open Set Module Filter Topology

namespace FurtherProofs.PropertyP

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {L : ℝ × E →L[ℝ] F} {l l' : ℝ × E →L[ℝ] V} {m : W →L[ℝ] V}

/-- The operator `L` with a time and with the conditions `l x + m w` for `x` and for further
unknowns `w`. -/
noncomputable def pathBorder (L : ℝ × E →L[ℝ] F) (l : ℝ × E →L[ℝ] V) (m : W →L[ℝ] V) :
    ℝ × E × W →L[ℝ] F × V :=
  border L l m ∘L (ContinuousLinearEquiv.prodAssoc ℝ ℝ E W).symm

@[simp]
theorem pathBorder_apply (L : ℝ × E →L[ℝ] F) (l : ℝ × E →L[ℝ] V) (m : W →L[ℝ] V) (x : ℝ × E × W) :
    pathBorder L l m x = (L (x.1, x.2.1), l (x.1, x.2.1) + m x.2.2) := rfl

theorem pathBorder_comp_inr (L : ℝ × E →L[ℝ] F) (l : ℝ × E →L[ℝ] V) (m : W →L[ℝ] V) :
    pathBorder L l m ∘L .inr ℝ ℝ (E × W) =
      border (L ∘L .inr ℝ ℝ E) (l ∘L .inr ℝ ℝ E) m := rfl

theorem continuous_pathBorder :
    Continuous fun p : (ℝ × E →L[ℝ] F) × (ℝ × E →L[ℝ] V) × (W →L[ℝ] V) =>
      pathBorder p.1 p.2.1 p.2.2 :=
  continuous_border.clm_comp continuous_const

theorem tendsto_pathBorder {α : Type*} {𝓕 : Filter α} {L : α → ℝ × E →L[ℝ] F}
    {L₀ : ℝ × E →L[ℝ] F} (hL : Tendsto L 𝓕 (𝓝 L₀)) {l : α → ℝ × E →L[ℝ] V} {l₀ : ℝ × E →L[ℝ] V}
    (hl : Tendsto l 𝓕 (𝓝 l₀)) {m : α → W →L[ℝ] V} {m₀ : W →L[ℝ] V} (hm : Tendsto m 𝓕 (𝓝 m₀)) :
    Tendsto (fun a => pathBorder (L a) (l a) (m a)) 𝓕 (𝓝 (pathBorder L₀ l₀ m₀)) := by
  have h1 := hL.prodMk_nhds (hl.prodMk_nhds hm)
  have h2 := (continuous_pathBorder.tendsto (L₀, l₀, m₀)).comp h1
  exact h2

namespace Invariance

/-- **Conditions which are onto on the kernel** are regular, if they make up for the index. -/
theorem isRegular_pathBorder [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hfred : (L ∘L .inr ℝ ℝ E).IsFredholm)
    (hind : (L ∘L .inr ℝ ℝ E).toLinearMap.index + finrank ℝ W = finrank ℝ V)
    (hL : Function.Surjective L) (h : ∀ v, ∃ x w, L x = 0 ∧ l x + m w = v) :
    IsRegular (X := ℝ × E × W) (pathBorder L l m) := by
  set D : (ℝ × E) × W →L[ℝ] V := l ∘L .fst ℝ _ _ + m ∘L .snd ℝ _ _
  obtain ⟨h1, h2⟩ := isFredholm_conditionOperator (D := D) (a := .id ℝ ℝ) hfred
  have h3 : Function.Surjective (conditionOperator L D (.id ℝ ℝ)) := by
    refine surjective_conditionOperator_iff.2 ⟨hL, fun v => ?_⟩
    obtain ⟨x, w, hx, hv⟩ := h v
    exact ⟨x.1, x.2, w, hx, hv⟩
  let e : ((W × ℝ) × E) ≃ₗ[ℝ] ℝ × E × W :=
    { toFun := fun u => (u.1.2, u.2, u.1.1)
      invFun := fun u => ((u.2.2, u.1), u.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h4 : ∀ u, pathBorder L l m (e u) = conditionOperator L D (.id ℝ ℝ) u := fun u => rfl
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := h3 y
    exact ⟨e u, hu⟩
  · have h5 : (pathBorder L l m).toLinearMap.ker =
        (conditionOperator L D (.id ℝ ℝ)).toLinearMap.ker.map e.toLinearMap := by
      ext u
      exact ⟨fun hu => ⟨e.symm u, hu, rfl⟩, fun ⟨u', hu', h⟩ => h ▸ hu'⟩
    have h6 : FiniteDimensional ℝ (conditionOperator L D (.id ℝ ℝ)).toLinearMap.ker := h1.finite_ker
    have h7 := LinearMap.index_of_surjective h3
    have h8 : finrank ℝ (pathBorder L l m).toLinearMap.ker =
        finrank ℝ (conditionOperator L D (.id ℝ ℝ)).toLinearMap.ker := by
      rw [h5]
      exact LinearEquiv.finrank_map_eq e _
    show finrank ℝ (pathBorder L l m).toLinearMap.ker = 1
    rw [finrank_self] at h2
    omega

/-- **Orientations along connected families of operators** with a common vector in the kernels. -/
theorem IsPositive.of_isPreconnected [CompleteSpace E] [CompleteSpace F] {J : E →L[ℝ] E}
    {J' : F →L[ℝ] F} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F) {T : Type*}
    [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S) {L : T → ℝ × E →L[ℝ] F}
    (hL : ContinuousOn L S) (hreg : ∀ t ∈ S, IsRegular (L t))
    (hLJ : ∀ t ∈ S, IsAlmostComplex J J' (L t ∘L .inr ℝ ℝ E)) {k : ℝ × E}
    (hk : ∀ t ∈ S, L t k = 0) {a b : T} (ha : a ∈ S) (hb : b ∈ S) (h : IsPositive J J' (L a) k) :
    IsPositive J J' (L b) k := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) h.2.1
  have h0 : 0 < l k := by rw [hl]; exact one_pos
  have hid : (.id ℝ ℝ : ℝ →L[ℝ] ℝ).IsInvertible := ⟨.refl ℝ ℝ, rfl⟩
  have h1 : Continuous fun L : ℝ × E →L[ℝ] F => (L.prod l).prodMap (.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
    have h2 : Continuous fun L : ℝ × E →L[ℝ] F => L.prod l := by
      have h3 : Continuous fun L : ℝ × E →L[ℝ] F =>
          .inl ℝ F ℝ ∘L L + (0 : ℝ × E →L[ℝ] F).prod l := by
        fun_prop
      exact h3.congr fun L => ContinuousLinearMap.ext fun x => by simp
    exact h2.prod_mapL ℝ continuous_const
  have h2 : borderSign J J' ((L b).prod l) = borderSign J J' ((L a).prod l) :=
    complexSign_eq_of_isPreconnected (borderComplex_comp_self hJ) (borderComplex'_comp_self hJ') hS
      (h1.comp_continuousOn hL)
      (fun t ht => ((hreg t ht).isInvertible (hk t ht) h0.ne').prodMap hid)
      (fun t ht => isAlmostComplex_prodMap_id (hLJ t ht)) hb ha
  exact isPositive_of_borderSign hJ hJ' (hreg b hb) (hLJ b hb) (hk b hb) h0 (h2.trans (h.2.2 l h0))

theorem pathBorder_eq_zero_iff (hl : ∀ x, L x = 0 → l' x = l x) (x : ℝ × E × W) :
    pathBorder L l' m x = 0 ↔ pathBorder L l m x = 0 := by
  simp only [pathBorder_apply, Prod.mk_eq_zero]
  exact and_congr_right fun h => by rw [hl _ h]

/-- **Other extensions of the conditions** from the kernel do not matter for the regularity. -/
theorem IsRegular.pathBorder_congr (h : IsRegular (X := ℝ × E × W) (pathBorder L l m))
    (hl : ∀ x, L x = 0 → l' x = l x) : IsRegular (X := ℝ × E × W) (pathBorder L l' m) := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨⟨t, x, w⟩, hx⟩ := h.1 (y.1, 0)
    obtain ⟨⟨t', x', w'⟩, hx'⟩ := h.1 (0, y.2 - (l' (t, x) + m w))
    have h1 : L (t, x) = y.1 := congrArg Prod.fst hx
    have h2 : L (t', x') = 0 := congrArg Prod.fst hx'
    have h3 : l (t', x') + m w' = y.2 - (l' (t, x) + m w) := congrArg Prod.snd hx'
    refine ⟨(t + t', x + x', w + w'), Prod.ext ?_ ?_⟩
    · exact (map_add L (t, x) (t', x')).trans (by rw [h1, h2, add_zero])
    · refine (congrArg₂ (· + ·) (map_add l' (t, x) (t', x')) (map_add m w w')).trans ?_
      rw [hl _ h2, add_add_add_comm, h3, add_sub_cancel]
  · have h1 : (pathBorder L l' m).ker = (pathBorder L l m).ker :=
      Submodule.ext fun x => pathBorder_eq_zero_iff hl x
    exact (congrArg (fun K : Submodule ℝ (ℝ × E × W) => finrank ℝ K) h1).trans h.2

variable {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : W →L[ℝ] W} {K' : V →L[ℝ] V}
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [CompleteSpace E] [CompleteSpace F]
  (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
  (hK : K ∘L K = -.id ℝ W) (hK' : K' ∘L K' = -.id ℝ V)
  (hL : IsAlmostComplex J J' (L ∘L .inr ℝ ℝ E)) {k : ℝ × E × W}

include hJ hJ' hK hK' hL

/-- **Other extensions of the conditions** from the kernel do not change the orientation. -/
theorem IsPositive.pathBorder_congr (hreg : IsRegular (X := ℝ × E × W) (pathBorder L l m))
    (hl : ∀ x, L x = 0 → l' x = l x)
    (h : IsPositive (J.prodMap K) (J'.prodMap K') (pathBorder L l m) k) :
    IsPositive (J.prodMap K) (J'.prodMap K') (pathBorder L l' m) k := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  have h1 : ∀ (t : ℝ) x, L x = 0 → (l + t • (l' - l)) x = l x := fun t x hx => by simp [hl x hx]
  have h2 := IsPositive.of_isPreconnected (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
    isPreconnected_univ (L := fun t : ℝ => pathBorder L (l + t • (l' - l)) m)
    (continuous_pathBorder.comp (continuous_const.prodMk ((continuous_const.add
      (continuous_id.smul continuous_const)).prodMk continuous_const))).continuousOn
    (fun t _ => hreg.pathBorder_congr (h1 t)) (fun t _ => by
      rw [pathBorder_comp_inr]
      exact hL.border K K' _ m) (k := k)
    (fun t _ => (pathBorder_eq_zero_iff (h1 t) k).2 h.1) (mem_univ 0) (mem_univ 1)
    (by simpa using h)
  simpa using h2

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [CompleteSpace E] [CompleteSpace F] hJ
  hJ' hK hK' hL in
/-- Isomorphisms of the values of the conditions do not matter for the regularity. -/
theorem IsRegular.pathBorder_comp (h : IsRegular (X := ℝ × E × W) (pathBorder L l m))
    {B : V →L[ℝ] V} (hB : B.IsInvertible) :
    IsRegular (X := ℝ × E × W) (pathBorder L (B ∘L l) (B ∘L m)) ∧
      ∀ x, pathBorder L (B ∘L l) (B ∘L m) x = 0 ↔ pathBorder L l m x = 0 := by
  have h0 : ∀ x, pathBorder L (B ∘L l) (B ∘L m) x =
      ((pathBorder L l m x).1, B (pathBorder L l m x).2) := fun x =>
    Prod.ext rfl (map_add B _ _).symm
  have h1 : ∀ x, pathBorder L (B ∘L l) (B ∘L m) x = 0 ↔ pathBorder L l m x = 0 := fun x => by
    rw [h0, Prod.mk_eq_zero, Prod.ext_iff]
    exact and_congr_right fun _ => hB.injective.eq_iff' (map_zero B)
  refine ⟨⟨fun y => ?_, ?_⟩, h1⟩
  · obtain ⟨v, hv⟩ := hB.bijective.2 y.2
    obtain ⟨x, hx⟩ := h.1 (y.1, v)
    exact ⟨x, by rw [h0, hx, hv]⟩
  · have h2 : (pathBorder L (B ∘L l) (B ∘L m)).ker = (pathBorder L l m).ker :=
      Submodule.ext h1
    exact (congrArg (fun K : Submodule ℝ (ℝ × E × W) => finrank ℝ K) h2).trans h.2

/-- **Isomorphisms of the values of the conditions** which are connected to the identity do not
change the orientation. -/
theorem IsPositive.pathBorder_comp (hreg : IsRegular (X := ℝ × E × W) (pathBorder L l m))
    {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S) {B : T → V →L[ℝ] V}
    (hB : ContinuousOn B S) (hinv : ∀ t ∈ S, (B t).IsInvertible) {a b : T} (ha : a ∈ S) (hb : b ∈ S)
    (hBa : B a = .id ℝ V) (h : IsPositive (J.prodMap K) (J'.prodMap K') (pathBorder L l m) k) :
    IsPositive (J.prodMap K) (J'.prodMap K') (pathBorder L (B b ∘L l) (B b ∘L m)) k := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  have h0 : ContinuousOn (fun t => (L, B t ∘L l, B t ∘L m)) S := continuousOn_const.prodMk
    ((hB.clm_comp continuousOn_const).prodMk (hB.clm_comp continuousOn_const))
  have h1 := continuous_pathBorder.comp_continuousOn h0
  have h2 := fun t ht => hreg.pathBorder_comp (hinv t ht)
  refine IsPositive.of_isPreconnected (E := E × W) (F := F × V) (prodMap_comp_self hJ hK)
    (prodMap_comp_self hJ' hK') hS h1 (fun t ht => (h2 t ht).1) (fun t _ => ?_)
    (fun t ht => ((h2 t ht).2 k).2 h.1) ha hb ?_
  · exact hL.border K K' (B t ∘L l ∘L .inr ℝ ℝ E) (B t ∘L m)
  · show IsPositive (J.prodMap K) (J'.prodMap K') (pathBorder L (B a ∘L l) (B a ∘L m)) k
    rwa [hBa, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp]

/-- **Complex linear isomorphisms carry the orientation along**, if they carry the conditions along
on the kernel. -/
theorem IsPositive.pathBorder_map {L' : ℝ × E →L[ℝ] F}
    (hL' : IsAlmostComplex J J' (L' ∘L .inr ℝ ℝ E))
    (hreg : IsRegular (X := ℝ × E × W) (pathBorder L l m))
    (hreg' : IsRegular (X := ℝ × E × W) (pathBorder L' l' m)) {U : E →L[ℝ] E}
    (hU : IsComplexIso J J U) {U' : F →L[ℝ] F} (hU' : IsComplexIso J' J' U')
    (hLU : ∀ x, L' (x.1, U x.2) = U' (L x)) (hl : ∀ x, L x = 0 → l' (x.1, U x.2) = l x)
    (h : IsPositive (J.prodMap K) (J'.prodMap K') (pathBorder L l m) k) :
    IsPositive (J.prodMap K) (J'.prodMap K') (pathBorder L' l' m) (k.1, U k.2.1, k.2.2) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  set l₁ : ℝ × E →L[ℝ] V := l ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap U.inverse
  have hl₁ : ∀ x, l₁ (x.1, U x.2) = l x := fun x =>
    congrArg (fun y => l (x.1, y)) (hU.isInvertible.inverse_apply_self x.2)
  have h1 : ∀ x, L' x = 0 → l₁ x = l' x := fun x hx => by
    have h2 : U (U.inverse x.2) = x.2 := hU.isInvertible.self_apply_inverse x.2
    have h3 := hLU (x.1, U.inverse x.2)
    have h4 := hl (x.1, U.inverse x.2) ((injective_iff_map_eq_zero U').1
      hU'.isInvertible.injective _ (h3.symm.trans (by rw [h2]; exact hx)))
    rw [h2] at h4
    exact h4.symm
  have h2 := hreg'.pathBorder_congr h1
  have h3 := IsPositive.map (E := E × W) (F := F × V) (prodMap_comp_self hJ hK)
    (prodMap_comp_self hJ' hK') hreg (hL.border K K' (l ∘L .inr ℝ ℝ E) m) h
    (hU.prodMap (isComplexIso_id K)) (hU'.prodMap (isComplexIso_id K')) (L' := pathBorder L' l₁ m)
    fun x => Prod.ext (hLU (x.1, x.2.1)) (congrArg (· + m x.2.2) (hl₁ (x.1, x.2.1)))
  exact h3.pathBorder_congr hJ hJ' hK hK' hL' h2 fun x hx => (h1 x hx).symm

end Invariance

end FurtherProofs.PropertyP
