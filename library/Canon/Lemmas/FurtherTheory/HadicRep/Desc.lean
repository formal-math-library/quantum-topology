/-
Natural families of linear maps on the weight representations over a representation.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.RepConstructions
import Canon.Lemmas.FurtherTheory.FockRosly.GeneratorMatrix

/-!
# Representations of the h-adic quantum group as colimits

A representation of the h-adic quantum group, not necessarily of finite rank, is a module over
`ℂ⟦X⟧` with operators for the generators, which is spanned by images of weight representations of
finite rank. It is their colimit: a linear map on it is the same as a natural family of linear maps
on the weight representations with a morphism to it.

## Main definitions

* `FurtherTheory.IsHadicRep Λ B α op`: the operators `op g` are those of a representation.

## Main results

* `FurtherTheory.IsHadicRep.exists_desc`, `FurtherTheory.IsHadicRep.exists_desc₂`: natural families
  of linear maps, in one and in two variables, come from linear maps on representations.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The inclusion of the first factor in the product. -/
def inl (W W' : HadicWeightRep Λ B α) : W ⟶ DefectTQFT.FockRosly.prodRep W W' where
  hom := LinearMap.inl ℂ⟦X⟧ W.M W'.M
  comm_H x := LinearMap.ext fun _ => Prod.ext rfl (map_zero (W'.H x)).symm
  comm_E i := LinearMap.ext fun _ => Prod.ext rfl (map_zero (W'.E i)).symm
  comm_F i := LinearMap.ext fun _ => Prod.ext rfl (map_zero (W'.F i)).symm

/-- The inclusion of the second factor in the product. -/
def inr (W W' : HadicWeightRep Λ B α) : W' ⟶ DefectTQFT.FockRosly.prodRep W W' where
  hom := LinearMap.inr ℂ⟦X⟧ W.M W'.M
  comm_H x := LinearMap.ext fun _ => Prod.ext (map_zero (W.H x)).symm rfl
  comm_E i := LinearMap.ext fun _ => Prod.ext (map_zero (W.E i)).symm rfl
  comm_F i := LinearMap.ext fun _ => Prod.ext (map_zero (W.F i)).symm rfl

/-- The sum of two linear maps, on the product of two weight representations. -/
def coprodMap {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {W W' : HadicWeightRep Λ B α}
    (f : W.M →ₗ[ℂ⟦X⟧] M) (f' : W'.M →ₗ[ℂ⟦X⟧] M) :
    (DefectTQFT.FockRosly.prodRep W W').M →ₗ[ℂ⟦X⟧] M :=
  LinearMap.coprod f f'

namespace IsEquivariant

open DefectTQFT.FockRosly

variable {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ M}
  {W W' : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M} {f' : W'.M →ₗ[ℂ⟦X⟧] M}

theorem apply (hf : IsEquivariant op W f) (g : 𝔥 ⊕ ι ⊕ ι) (w : W.M) :
    f (generatorOp W g w) = op g (f w) :=
  LinearMap.congr_fun (hf g) w

theorem comp (hf : IsEquivariant op W f) (h : W' ⟶ W) : IsEquivariant op W' (f ∘ₗ h.hom) :=
  fun g => LinearMap.ext fun w => by
    have e : h.hom (generatorOp W' g w) = generatorOp W g (h.hom w) := by
      obtain x | i | i := g
      · exact LinearMap.congr_fun (h.comm_H x) w
      · exact LinearMap.congr_fun (h.comm_E i) w
      · exact LinearMap.congr_fun (h.comm_F i) w
    exact (congrArg f e).trans (hf.apply g _)

theorem zero : IsEquivariant op W 0 := fun _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero]

theorem coprod (hf : IsEquivariant op W f) (hf' : IsEquivariant op W' f') :
    IsEquivariant op (prodRep W W') (coprodMap f f') := fun g => by
  refine LinearMap.ext fun (w : W.M × W'.M) => ?_
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (hf.apply g w.1) (hf'.apply g w.2)).trans
    (map_add (op g) _ _).symm)
  obtain x | i | i := g <;> rfl

/-- The kernel of an equivariant map is stable. -/
theorem isStable_ker (hf : IsEquivariant op W f) : IsStable W (LinearMap.ker f) where
  E_mem i v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    exact (hf.apply (.inr (.inl i)) v).trans ((congrArg (op _) hv).trans (map_zero _))
  F_mem i v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    exact (hf.apply (.inr (.inr i)) v).trans ((congrArg (op _) hv).trans (map_zero _))
  proj_mem l v hv := by
    classical
    rw [LinearMap.mem_ker] at hv ⊢
    have hmem (m) : f (W.weightProj m v) ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) m :=
      map_mem_weightSpace (fun x u => hf.apply (.inl x) u) (W.weightProj_mem m v)
    by_cases hl : HadicWeightRep.weightSpace W.H l = ⊥
    · have h := W.weightProj_mem l v
      rw [hl, Submodule.mem_bot] at h
      rw [h, map_zero]
    refine (Submodule.disjoint_def.1 (HadicWeightRep.iSupIndep_weightSpace
      (fun x => op (.inl x)) l)) _ (hmem l) ?_
    have h := congrArg f (sum_weightProj W v)
    rw [← Finset.add_sum_erase _ _ ((Set.Finite.mem_toFinset _).2 hl), map_add, hv,
      add_eq_zero_iff_eq_neg, map_sum] at h
    rw [h]
    exact neg_mem (sum_mem fun m hm => Submodule.mem_iSup_of_mem m
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hm) (hmem m)))

end IsEquivariant

variable (Λ B α) in
/-- The operators `op g` are those of a representation of the h-adic quantum group: the module is
spanned by images of weight representations of finite rank. -/
def IsHadicRep {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ M) : Prop :=
  ⨆ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M) (_ : IsEquivariant op W f),
    LinearMap.range f = ⊤

namespace IsHadicRep

variable {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ M}

/-- Every element of a representation lies in the image of a weight representation. -/
theorem exists_apply_eq (h : IsHadicRep Λ B α op) (m : M) :
    ∃ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M) (w : W.M), IsEquivariant op W f ∧
      f w = m := by
  let S : Submodule ℂ⟦X⟧ M :=
    { carrier := {m | ∃ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M) (w : W.M),
        IsEquivariant op W f ∧ f w = m}
      add_mem' := by
        rintro _ _ ⟨W, f, w, hf, rfl⟩ ⟨W', f', w', hf', rfl⟩
        exact ⟨_, _, (w, w'), hf.coprod hf', rfl⟩
      zero_mem' := ⟨HadicWeightRep.trivial Λ B α, 0, (0 : ℂ⟦X⟧), .zero, rfl⟩
      smul_mem' := by
        rintro s _ ⟨W, f, w, hf, rfl⟩
        exact ⟨W, f, s • w, hf, map_smul f s w⟩ }
  have hm : m ∈ ⨆ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M) (_ : IsEquivariant op W f),
      LinearMap.range f := h ▸ Submodule.mem_top
  refine (show _ ≤ S from iSup_le fun W => iSup_le fun f => iSup_le fun hf => ?_) hm
  rintro _ ⟨w, rfl⟩
  exact ⟨W, f, w, hf, rfl⟩

/-- **A representation is the colimit of the weight representations over it**: a natural family of
linear maps on the weight representations with a morphism to `M` is induced by a linear map on
`M`. -/
theorem exists_desc (h : IsHadicRep Λ B α op) {Q : Type*} [AddCommGroup Q] [Module ℂ⟦X⟧ Q]
    (Φ : ∀ W : HadicWeightRep Λ B α, (W.M →ₗ[ℂ⟦X⟧] M) → W.M →ₗ[ℂ⟦X⟧] Q)
    (hΦ : ∀ (W W' : HadicWeightRep Λ B α) (h : W ⟶ W') (f : W'.M →ₗ[ℂ⟦X⟧] M),
      IsEquivariant op W' f → ∀ w : W.M, Φ W (f ∘ₗ h.hom) w = Φ W' f (h.hom w)) :
    ∃ T : M →ₗ[ℂ⟦X⟧] Q, ∀ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M),
      IsEquivariant op W f → ∀ w, T (f w) = Φ W f w := by
  have h₀ {W : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M} (hf : IsEquivariant op W f) (w : W.M)
      (hw : f w = 0) : Φ W f w = 0 := by
    let U := DefectTQFT.FockRosly.subRep _ hf.isStable_ker
    let i : U ⟶ W := DefectTQFT.FockRosly.subRepHom _ hf.isStable_ker
    let u : U.M := ⟨w, hw⟩
    have hi : f ∘ₗ i.hom = (f ∘ₗ i.hom) ∘ₗ (0 : U ⟶ U).hom :=
      LinearMap.ext fun v => v.2.trans (map_zero (f ∘ₗ i.hom)).symm
    exact (hΦ _ W i f hf u).symm.trans ((congrArg (fun f => Φ _ f u) hi).trans
      ((hΦ _ _ 0 _ (hf.comp i) u).trans (map_zero _)))
  have h₁ {W W' : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M} {f' : W'.M →ₗ[ℂ⟦X⟧] M}
      (hf : IsEquivariant op W f) (hf' : IsEquivariant op W' f') (w : W.M) (w' : W'.M) :
      Φ (DefectTQFT.FockRosly.prodRep W W') (coprodMap f f') (w, w') = Φ W f w + Φ W' f' w' := by
    have e : ((w, w') : (DefectTQFT.FockRosly.prodRep W W').M) =
        (inl W W').hom w + (inr W W').hom w' :=
      Prod.ext (add_zero w).symm (zero_add w').symm
    rw [e, map_add, ← hΦ _ _ _ _ (hf.coprod hf'), ← hΦ _ _ _ _ (hf.coprod hf')]
    exact congrArg₂ (· + ·) (congrArg (fun f => Φ W f w) (LinearMap.coprod_inl f f'))
      (congrArg (fun f => Φ W' f w') (LinearMap.coprod_inr f f'))
  have h₂ {W W' : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M} {f' : W'.M →ₗ[ℂ⟦X⟧] M}
      (hf : IsEquivariant op W f) (hf' : IsEquivariant op W' f') (w : W.M) (w' : W'.M)
      (e : f w = f' w') : Φ W f w = Φ W' f' w' := by
    have := h₀ (hf.coprod hf') (w, -w') ((congrArg₂ (· + ·) e (map_neg f' w')).trans
      (add_neg_cancel _))
    rw [h₁ hf hf', map_neg, add_neg_eq_zero] at this
    exact this
  choose W f w hf hw using h.exists_apply_eq
  refine ⟨⟨⟨fun m => Φ (W m) (f m) (w m), fun m m' => ?_⟩, fun s m => ?_⟩,
    fun W' f' hf' w' => h₂ (hf _) hf' _ _ (hw _)⟩
  · exact (h₂ (hf _) ((hf m).coprod (hf m')) _ (w m, w m') ((hw _).trans
      (congrArg₂ (· + ·) (hw m) (hw m')).symm)).trans (h₁ (hf m) (hf m') _ _)
  · exact (h₂ (hf _) (hf m) _ (s • w m) ((hw _).trans
      ((map_smul (f m) _ _).trans (congrArg (s • ·) (hw m))).symm)).trans (map_smul _ _ _)

/-- Linear maps on a representation are equal if they agree on the images of the weight
representations. -/
theorem hom_ext (h : IsHadicRep Λ B α op) {Q : Type*} [AddCommGroup Q] [Module ℂ⟦X⟧ Q]
    {T T' : M →ₗ[ℂ⟦X⟧] Q} (e : ∀ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M),
      IsEquivariant op W f → ∀ w, T (f w) = T' (f w)) : T = T' :=
  LinearMap.ext fun m => by
    obtain ⟨W, f, w, hf, rfl⟩ := h.exists_apply_eq m
    exact e W f hf w

variable {M' : Type*} [AddCommGroup M'] [Module ℂ⟦X⟧ M'] {op' : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ M'}

theorem hom_ext₂ (h : IsHadicRep Λ B α op) (h' : IsHadicRep Λ B α op') {Q : Type*}
    [AddCommGroup Q] [Module ℂ⟦X⟧ Q] {T T' : M ⊗[ℂ⟦X⟧] M' →ₗ[ℂ⟦X⟧] Q}
    (e : ∀ (W W' : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M) (f' : W'.M →ₗ[ℂ⟦X⟧] M'),
      IsEquivariant op W f → IsEquivariant op' W' f' → ∀ w w',
        T (f w ⊗ₜ f' w') = T' (f w ⊗ₜ f' w')) : T = T' :=
  TensorProduct.ext' fun m m' => by
    obtain ⟨W, f, w, hf, rfl⟩ := h.exists_apply_eq m
    obtain ⟨W', f', w', hf', rfl⟩ := h'.exists_apply_eq m'
    exact e W W' f f' hf hf' w w'

/-- The same for families in two variables. -/
theorem exists_desc₂ (h : IsHadicRep Λ B α op) (h' : IsHadicRep Λ B α op') {Q : Type*}
    [AddCommGroup Q] [Module ℂ⟦X⟧ Q] (Φ : ∀ W W' : HadicWeightRep Λ B α, (W.M →ₗ[ℂ⟦X⟧] M) →
      (W'.M →ₗ[ℂ⟦X⟧] M') → W.M ⊗[ℂ⟦X⟧] W'.M →ₗ[ℂ⟦X⟧] Q)
    (hΦ : ∀ (V V' W W' : HadicWeightRep Λ B α) (h : V ⟶ W) (h' : V' ⟶ W')
      (f : W.M →ₗ[ℂ⟦X⟧] M) (f' : W'.M →ₗ[ℂ⟦X⟧] M') (v : V.M) (v' : V'.M),
      Φ V V' (f ∘ₗ h.hom) (f' ∘ₗ h'.hom) (v ⊗ₜ v') = Φ W W' f f' (h.hom v ⊗ₜ h'.hom v')) :
    ∃ T : M ⊗[ℂ⟦X⟧] M' →ₗ[ℂ⟦X⟧] Q, ∀ (W W' : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M)
      (f' : W'.M →ₗ[ℂ⟦X⟧] M'), IsEquivariant op W f → IsEquivariant op' W' f' →
        ∀ w w', T (f w ⊗ₜ f' w') = Φ W W' f f' (w ⊗ₜ w') := by
  choose S hS using fun (W' : HadicWeightRep Λ B α) (f' : W'.M →ₗ[ℂ⟦X⟧] M') => h.exists_desc
    (fun W f => TensorProduct.curry (Φ W W' f f'))
    fun V W h f _ v => LinearMap.ext fun v' => hΦ V W' W W' h (𝟙 W') f f' v v'
  obtain ⟨T, hT⟩ := h'.exists_desc (fun W' f' => (S W' f').flip) fun V' W' g f' _ v' =>
    h.hom_ext fun W f hf w => (congrArg (· v') (hS V' (f' ∘ₗ g.hom) W f hf w)).trans
      ((hΦ W V' W W' (𝟙 W) g f f' w v').trans (congrArg (· (g.hom v')) (hS W' f' W f hf w)).symm)
  exact ⟨TensorProduct.lift T.flip, fun W W' f f' hf hf' w w' =>
    (congrArg (· (f w)) (hT W' f' hf' w')).trans (congrArg (· w') (hS W' f' W f hf w))⟩

end IsHadicRep

end FurtherTheory
