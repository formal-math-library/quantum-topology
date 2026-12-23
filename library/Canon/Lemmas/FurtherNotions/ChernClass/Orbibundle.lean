/-
Complex vector bundles over orbifolds.
-/
import Canon.FurtherNotions.ChernClass
import Mathlib.Topology.VectorBundle.Basic

/-!
# Complex vector bundles over orbifolds

The complex vector bundles in the definition of Chern classes are carried along homeomorphisms, and
the fibre product of two of them is their sum.  A space with local trivialisations is one.

## Main results

* `IsComplexOrbibundle.of_homeomorph`: homeomorphic spaces.
* `IsComplexOrbibundle.of_trivialisations`: vector bundles over spaces.
* `IsComplexOrbibundle.sum`: sums.
-/

universe u v

open Set

noncomputable section

namespace IsComplexOrbibundle

section Basic

variable {V B : Type u} {V' B' : Type v} [MulAction ℂ V] [MulAction ℂ V'] [TopologicalSpace V]
  [TopologicalSpace V'] [TopologicalSpace B] [TopologicalSpace B'] {p : C(V, B)} {p' : C(V', B')}
  {r : ℕ}

/-- The multiplication by numbers respects the fibres. -/
theorem proj_smul (hp : IsComplexOrbibundle p r) (a : ℂ) (x : V) : p (a • x) = p x := by
  obtain ⟨U, _, φ, ψ, h, -⟩ := hp
  obtain ⟨-, hb, -, -, hr, hpr, hs, -⟩ := h (p x)
  obtain ⟨⟨u, y⟩, hx⟩ := hr.symm.subset hb
  rw [← hx, ← hs, hpr, hpr]

/-- The vectors of a bundle of rank zero are zero. -/
theorem zero_smul_eq (hp : IsComplexOrbibundle p 0) (x : V) : (0 : ℂ) • x = x := by
  obtain ⟨U, _, φ, ψ, h, -⟩ := hp
  obtain ⟨-, hb, -, -, hr, -, hs, -⟩ := h (p x)
  obtain ⟨⟨u, y⟩, hx⟩ := hr.symm.subset hb
  rw [← hx, ← hs, Subsingleton.elim ((0 : ℂ) • y) y]

/-- **A space homeomorphic to a complex vector bundle** over an orbifold is one. -/
theorem of_homeomorph (hp : IsComplexOrbibundle p' r) (e : B ≃ₜ B') (i : V ≃ₜ V')
    (hi : ∀ (a : ℂ) x, i (a • x) = a • i x) (h : ∀ x, p' (i x) = e (p x)) :
    IsComplexOrbibundle p r := by
  obtain ⟨U, _, φ, ψ, hc, hA⟩ := hp
  refine ⟨fun b => U (e b), fun _ => inferInstance, fun b => (e.symm : C(B', B)).comp (φ (e b)),
    fun b => (i.symm : C(V', V)).comp (ψ (e b)), fun b => ?_, fun b b' u u' hu =>
      (hA _ _ u u' (e.symm.injective hu)).imp fun A hA y => congrArg i.symm (hA y)⟩
  obtain ⟨_, ⟨u, hu⟩, hφ, hψ, hr, hpr, hs, G, _, _, _, _, ρ, hU, hV⟩ := hc (e b)
  have h' (x) : p (i.symm x) = e.symm (p' x) :=
    e.injective (by rw [← h, i.apply_symm_apply, e.apply_symm_apply])
  refine ⟨inferInstance, ⟨u, e.symm_apply_eq.2 hu⟩, e.symm.isOpenMap.comp hφ,
    i.symm.isOpenMap.comp hψ, Set.ext fun x => ?_,
    fun u y => (h' _).trans (congrArg e.symm (hpr u y)), fun a u y => ?_, G, inferInstance,
    inferInstance, inferInstance, inferInstance, ρ,
    fun u v => e.symm.injective.eq_iff.trans (hU u v),
    fun u v y z => i.symm.injective.eq_iff.trans (hV u v y z)⟩
  · have hx := Set.ext_iff.1 hr (i x)
    rw [mem_preimage, h] at hx
    exact (exists_congr fun q => i.symm_apply_eq).trans
      (hx.trans (exists_congr fun u => e.symm_apply_eq.symm))
  · exact i.symm_apply_eq.2 ((hs a u y).trans (by rw [hi, ContinuousMap.comp_apply]; simp))

end Basic

variable {V W S B : Type} [MulAction ℂ V] [MulAction ℂ W] [MulAction ℂ S] [TopologicalSpace V]
  [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace B] {p : C(V, B)} {q : C(W, B)}
  {π : C(S, B)} {r s : ℕ}

/-- **A space with local trivialisations** that are linear on the fibres is a complex vector
bundle. -/
theorem of_trivialisations [T2Space B] {E : B → Type} [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] (mk : ∀ b, E b → V) (h : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ ψ : C(U × (Fin r → ℂ), V), IsOpenMap ψ ∧ range ψ = p ⁻¹' U ∧ (∀ u y, p (ψ (u, y)) = u) ∧
        (∀ (a : ℂ) u y, ψ (u, a • y) = a • ψ (u, y)) ∧ ψ.toFun.Injective ∧
          ∀ u : U, ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] E u, ∀ y, ψ (u, y) = mk u (L y)) :
    IsComplexOrbibundle p r := by
  choose U hU hb ψ hψ hr hp hs hinj L hL using h
  refine ⟨fun b => U b, fun _ => inferInstance, fun b => ⟨_, continuous_subtype_val⟩, ψ,
    fun b => ⟨inferInstance, ⟨⟨b, hb b⟩, rfl⟩, (hU b).isOpenMap_subtype_val, hψ b,
      (hr b).trans (congrArg _ Subtype.range_coe.symm), hp b, hs b, ?_⟩, ?_⟩
  · let _ : MulAction Unit (U b) := { smul _ u := u, one_smul _ := rfl, mul_smul _ _ _ := rfl }
    exact ⟨Unit, inferInstance, inferInstance, inferInstance, ⟨fun _ => continuous_id⟩, 1,
      fun u v => Subtype.ext_iff.symm.trans ⟨fun h => ⟨1, h⟩, fun ⟨_, h⟩ => h⟩, fun u v y z =>
        (hinj b).eq_iff.trans (Prod.mk_inj.trans ⟨fun h => ⟨1, h⟩, fun ⟨_, h⟩ => h⟩)⟩
  · rintro b b' ⟨u, hu⟩ ⟨u', hu'⟩ h
    obtain rfl : u = u' := h
    refine ⟨(L b ⟨u, hu⟩).trans (L b' ⟨u, hu'⟩).symm, fun y => ?_⟩
    rw [hL, hL, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- **Vector bundles** are complex vector bundles in this sense. -/
theorem of_vectorBundle [T2Space B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    [MulAction ℂ (Bundle.TotalSpace F E)]
    (hE : ∀ (a : ℂ) (x : Bundle.TotalSpace F E), a • x = ⟨x.proj, a • x.2⟩)
    (L : F ≃L[ℂ] (Fin r → ℂ)) : IsComplexOrbibundle
      ⟨Bundle.TotalSpace.proj (F := F) (E := E), FiberBundle.continuous_proj F E⟩ r := by
  refine .of_trivialisations (E := E) (fun b => .mk b) fun b => ?_
  let e := trivializationAt F E b
  have hc : Continuous fun q : e.baseSet × (Fin r → ℂ) =>
      (⟨q.1, e.symm q.1 (L.symm q.2)⟩ : Bundle.TotalSpace F E) :=
    e.continuousOn_symm.comp_continuous (f := fun q : e.baseSet × (Fin r → ℂ) =>
      ((q.1 : B), L.symm q.2)) (by fun_prop) fun q => ⟨q.1.2, mem_univ _⟩
  have he (q : e.baseSet × (Fin r → ℂ)) : e ⟨q.1, e.symm q.1 (L.symm q.2)⟩ = (↑q.1, L.symm q.2) :=
    e.apply_mk_symm q.1.2 _
  refine ⟨e.baseSet, e.open_baseSet, mem_baseSet_trivializationAt F E b, ⟨_, hc⟩, fun O hO => ?_,
    Subset.antisymm ?_ fun x hx => ?_, fun _ _ => rfl, fun a u y => ?_, fun q q' h => ?_,
    fun u => ⟨L.symm.toLinearEquiv.trans (e.linearEquivAt ℂ u u.2).symm, fun y => rfl⟩⟩
  · have h1 := e.open_baseSet.isOpenMap_subtype_val.prodMap L.symm.toHomeomorph.isOpenMap O hO
    convert e.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target h1 ?_ using 1
    · rw [image_image]
      exact image_congr fun q _ => e.mk_symm q.1.2 _
    · rintro _ ⟨q, _, rfl⟩
      exact e.mem_target.2 q.1.2
  · rintro _ ⟨q, rfl⟩
    exact q.1.2
  · refine ⟨(⟨x.proj, hx⟩, L (e x).2), congrArg (Bundle.TotalSpace.mk x.proj) ?_⟩
    rw [L.symm_apply_apply, e.symm_proj_apply x hx]
  · have h1 := (e.symmₗ ℂ (u : B)).map_smul a (L.symm y)
    rw [e.symmₗ_apply u.2, e.symmₗ_apply u.2, ← L.symm.map_smul] at h1
    exact (congrArg (Bundle.TotalSpace.mk _) h1).trans (hE a ⟨u, e.symm u (L.symm y)⟩).symm
  · have h1 := (he q).symm.trans ((congrArg e h).trans (he q'))
    exact Prod.ext (Subtype.ext (Prod.mk.inj h1).1) (L.symm.injective (Prod.mk.inj h1).2)

/-- **The sum** of two complex vector bundles is their fibre product. -/
theorem sum (hp : IsComplexOrbibundle p r) (hq : IsComplexOrbibundle q s)
    (i : S ≃ₜ {x : V × W // p x.1 = q x.2}) (hπ : ∀ x, p (i x).1.1 = π x)
    (hi : ∀ (a : ℂ) x, (i (a • x)).1 = (a • (i x).1.1, a • (i x).1.2)) :
    IsComplexOrbibundle π (r + s) := by
  obtain ⟨U, _, α, φ, hU, hA⟩ := hp
  obtain ⟨X, _, β, ψ, hX, hB⟩ := hq
  let L : (Fin (r + s) → ℂ) ≃L[ℂ] (Fin r → ℂ) × (Fin s → ℂ) := .ofFinrankEq (by simp)
  have hz (b) (z : {z : U b × X b // α b z.1 = β b z.2}) (y : Fin (r + s) → ℂ) :
      p (φ b (z.1.1, (L y).1)) = q (ψ b (z.1.2, (L y).2)) :=
    ((hU b).2.2.2.2.2.1 _ _).trans (z.2.trans ((hX b).2.2.2.2.2.1 _ _).symm)
  have hc (b) : Continuous fun z : {z : U b × X b // α b z.1 = β b z.2} × (Fin (r + s) → ℂ) =>
      (⟨(φ b (z.1.1.1, (L z.2).1), ψ b (z.1.1.2, (L z.2).2)), hz b z.1 z.2⟩ :
        {x : V × W // p x.1 = q x.2}) := by fun_prop
  refine ⟨fun b => {z : U b × X b // α b z.1 = β b z.2}, fun _ => inferInstance,
    fun b => ⟨fun z => α b z.1.1, by fun_prop⟩, fun b => ⟨_, i.symm.continuous.comp (hc b)⟩,
    fun b => ?_, fun b b' z z' h => ?_⟩
  · obtain ⟨_, ⟨u₀, hu₀⟩, hα, hφ, hr, hpr, hs, G, _, _, _, _, ρ, hU, hV⟩ := hU b
    obtain ⟨_, ⟨x₀, hx₀⟩, hβ, hψ, hr', hpr', hs', H, _, _, _, _, σ, hX, hW⟩ := hX b
    have hact (g : G × H) (z : {z : U b × X b // α b z.1 = β b z.2}) :
        α b (g.1 • z.1.1) = β b (g.2 • z.1.2) :=
      ((hU _ _).2 ⟨g.1, rfl⟩).symm.trans (z.2.trans ((hX _ _).2 ⟨g.2, rfl⟩))
    let _ : MulAction (G × H) {z : U b × X b // α b z.1 = β b z.2} :=
      { smul g z := ⟨(g.1 • z.1.1, g.2 • z.1.2), hact g z⟩
        one_smul z := Subtype.ext (Prod.ext (one_smul G z.1.1) (one_smul H z.1.2))
        mul_smul g h z :=
          Subtype.ext (Prod.ext (mul_smul g.1 h.1 z.1.1) (mul_smul g.2 h.2 z.1.2)) }
    let τ : G × H →* Module.End ℂ (Fin (r + s) → ℂ) :=
      { toFun g := L.symm.toLinearMap ∘ₗ (ρ g.1).prodMap (σ g.2) ∘ₗ L.toLinearMap
        map_one' := LinearMap.ext fun y => by simp
        map_mul' g h := LinearMap.ext fun y => by simp }
    have hπz (z : {z : U b × X b // α b z.1 = β b z.2}) (y : Fin (r + s) → ℂ) :
        π (i.symm ⟨(φ b (z.1.1, (L y).1), ψ b (z.1.2, (L y).2)), hz b z y⟩) = α b z.1.1 :=
      (hπ _).symm.trans ((congrArg (fun w => p w.1.1) (i.apply_symm_apply _)).trans (hpr _ _))
    have hmem (x : S) {v v' y y'} (h₁ : φ b (v, y) = (i x).1.1) (h₂ : ψ b (v', y') = (i x).1.2) :
        α b v = β b v' := by rw [← hpr v y, h₁, (i x).2, ← h₂, hpr']
    refine ⟨inferInstance, ⟨⟨(u₀, x₀), hu₀.trans hx₀.symm⟩, hu₀⟩, fun O hO => ?_, fun O hO => ?_,
      ?_, hπz, fun a z y => ?_, G × H, inferInstance, inferInstance, inferInstance, ⟨fun g => ?_⟩,
      τ, fun z w => ?_, fun z w y y' => ?_⟩
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨⟨⟨u, x⟩, hux⟩, huO, rfl⟩
      obtain ⟨O, h, rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨N, N', hN, hN', hu, hx, hNO⟩ := isOpen_prod_iff.1 h u x huO
      refine Filter.mem_of_superset (Filter.inter_mem ((hα N hN).mem_nhds ⟨u, hu, rfl⟩)
        ((hβ N' hN').mem_nhds ⟨x, hx, hux.symm⟩)) ?_
      rintro _ ⟨⟨v, hv, rfl⟩, y, hy, hvy⟩
      exact ⟨⟨(v, y), hvy.symm⟩, hNO ⟨hv, hy⟩, rfl⟩
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨⟨⟨⟨u, x⟩, hux⟩, y⟩, huO, rfl⟩
      let κ : (U b × (Fin r → ℂ)) × (X b × (Fin s → ℂ)) → (U b × X b) × (Fin (r + s) → ℂ) :=
        fun z => ((z.1.1, z.2.1), L.symm (z.1.2, z.2.2))
      obtain ⟨O, h, rfl⟩ := (Topology.IsInducing.subtypeVal.prodMap .id).isOpen_iff.1 hO
      have hκ : IsOpen (κ ⁻¹' O) := h.preimage (by fun_prop)
      obtain ⟨N, N', hN, hN', hu, hx, hNO⟩ := isOpen_prod_iff.1 hκ (u, (L y).1) (x, (L y).2)
        (by simpa [κ] using huO)
      refine Filter.mem_of_superset (((((hφ N hN).prod (hψ N' hN')).preimage
        continuous_subtype_val).preimage i.continuous).mem_nhds ?_) ?_
      · simpa using ⟨⟨_, _, hu, rfl⟩, _, _, hx, rfl⟩
      · rintro x' ⟨⟨⟨v, z⟩, hv, h₁⟩, ⟨v', z'⟩, hv', h₂⟩
        exact ⟨(⟨(v, v'), hmem _ h₁ h₂⟩, L.symm (z, z')), @hNO ((v, z), (v', z')) ⟨hv, hv'⟩,
          i.symm_apply_eq.2 (Subtype.ext (Prod.ext (by simpa using h₁) (by simpa using h₂)))⟩
    · refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨z.1, (hπz _ _).symm⟩
      · obtain ⟨z, hz⟩ := hx
        obtain ⟨⟨v, y⟩, h₁⟩ := hr.symm.subset ⟨z.1.1, hz.trans (hπ x).symm⟩
        obtain ⟨⟨v', y'⟩, h₂⟩ := hr'.symm.subset
          ⟨z.1.2, z.2.symm.trans (hz.trans ((hπ x).symm.trans (i x).2))⟩
        exact ⟨(⟨(v, v'), hmem _ h₁ h₂⟩, L.symm (y, y')),
          i.symm_apply_eq.2 (Subtype.ext (Prod.ext (by simpa using h₁) (by simpa using h₂)))⟩
    · refine i.symm_apply_eq.2 (Subtype.ext ?_)
      refine Eq.trans ?_ (hi a _).symm
      simp [hs, hs']
    · exact (((continuous_const_smul g.1).comp continuous_subtype_val.fst).prodMk
        ((continuous_const_smul g.2).comp continuous_subtype_val.snd)).subtype_mk _
    · constructor
      · intro h
        obtain ⟨g, hg⟩ := (hU _ _).1 h
        obtain ⟨h', hh⟩ := (hX _ _).1 (z.2.symm.trans (h.trans w.2))
        exact ⟨(g, h'), Subtype.ext (Prod.ext hg hh)⟩
      · rintro ⟨g, rfl⟩
        exact (hU _ _).2 ⟨g.1, rfl⟩
    · refine i.symm.injective.eq_iff.trans (Subtype.ext_iff.trans (Prod.ext_iff.trans
        ((and_congr (hV _ _ _ _) (hW _ _ _ _)).trans ?_)))
      constructor
      · rintro ⟨⟨g, hg, hy⟩, h, hh, hy'⟩
        exact ⟨(g, h), Subtype.ext (Prod.ext hg hh), L.symm_apply_eq.2 (Prod.ext hy hy')⟩
      · rintro ⟨g, rfl, rfl⟩
        exact ⟨⟨g.1, rfl, by simp [τ]⟩, g.2, rfl, by simp [τ]⟩
  · obtain ⟨A, hA⟩ := hA b b' _ _ h
    obtain ⟨A', hA'⟩ := hB b b' _ _ (z.2.symm.trans (h.trans z'.2))
    refine ⟨L.toLinearEquiv.trans ((A.prodCongr A').trans L.symm.toLinearEquiv), fun y => ?_⟩
    exact congrArg i.symm (Subtype.ext
      (Prod.ext ((hA _).trans (by simp)) ((hA' _).trans (by simp))))

end IsComplexOrbibundle

end
