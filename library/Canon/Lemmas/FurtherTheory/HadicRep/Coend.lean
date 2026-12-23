/-
The coend of the category of representations of the h-adic quantum group.
-/
import Canon.Lemmas.CoendAlgebra.OfUniversal
import Canon.Lemmas.DefectTQFT.FockRosly.DualMerge
import Canon.Lemmas.DefectTQFT.FockRosly.EntryCoend
import Canon.Lemmas.FurtherTheory.HadicRep.Braiding
import Canon.Lemmas.FurtherTheory.HadicRep.Dual
import Canon.Lemmas.FurtherTheory.HadicRep.InnerHom

/-!
# The coend of the representations of the h-adic quantum group

The coend `∫^V V* ⊗ V` of the category of representations of the h-adic quantum group is the module
of the matrix entries of its weight representations of finite rank. For each braiding it carries the
structure of a coend algebra.

## Main definitions

* `FurtherTheory.HadicRep.coend Λ B α`: the coend.
* `FurtherTheory.HadicRep.leg V`: its maps.

## Main results

* `FurtherTheory.HadicRep.nonempty_coendAlgebra`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep DefectTQFT.FockRosly

noncomputable section

namespace FurtherTheory.HadicRep

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- A morphism of weight representations. -/
def ofHom {W W' : HadicWeightRep Λ B α} (f : W ⟶ W') : ofRep W ⟶ ofRep W' :=
  ofEquivariant (M := ofRep W') (IsEquivariant.comp (f := LinearMap.id) (fun _ => rfl) f)

/-- The action of the generators on the entries of a representation. -/
def pairOp (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) : EntryPair W →ₗ[ℂ⟦X⟧] EntryPair W :=
  tensorOp (ofRep (dual W)) (ofRep W) g 0 1

theorem pairOp_tmul (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (φ : Module.Dual ℂ⟦X⟧ W.M)
    (v : W.M) : pairOp W g (φ ⊗ₜ v) = ∑ k, (show Module.Dual ℂ⟦X⟧ W.M from
      (ofRep (dual W)).entry g 0 k φ) ⊗ₜ[ℂ⟦X⟧] (show W.M from (ofRep W).entry g k 1 v) :=
  (congrArg (fun T : Module.End ℂ⟦X⟧ ((dual W).M ⊗[ℂ⟦X⟧] W.M) => T (φ ⊗ₜ[ℂ⟦X⟧] v))
    (entry_tensor (ofRep (dual W)) (ofRep W) g 0 1).symm).trans
      (entry_tensor_tmul (ofRep (dual W)) (ofRep W) g 0 1 φ v)

theorem isEntryNatural_pairOp (g : 𝔥 ⊕ ι ⊕ ι) :
    IsEntryNatural fun W : HadicWeightRep Λ B α => EntryCoend.incl W ∘ₗ pairOp W g := by
  intro W W' f φ v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pairOp_tmul, pairOp_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ := (ofHom (dualHom f)).comm_entry g 0 k φ
  have h₂ := (ofHom f).comm_entry g k 1 v
  refine Eq.trans ?_ ((EntryCoend.isEntryNatural_incl W W' f
    ((ofRep (dual W')).entry g 0 k φ) ((ofRep W).entry g k 1 v)).trans ?_)
  · exact congrArg (fun ψ : Module.Dual ℂ⟦X⟧ W.M =>
      EntryCoend.incl W (ψ ⊗ₜ[ℂ⟦X⟧] (ofRep W).entry g k 1 v)) h₁.symm
  · exact congrArg (fun w : W'.M => EntryCoend.incl W'
      ((show Module.Dual ℂ⟦X⟧ W'.M from (ofRep (dual W')).entry g 0 k φ) ⊗ₜ[ℂ⟦X⟧] w)) h₂

/-- The action of the generators on the coend. -/
def coendOp (g : 𝔥 ⊕ ι ⊕ ι) : EntryCoend Λ B α →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
  EntryCoend.desc fun W => EntryCoend.incl W ∘ₗ pairOp W g

theorem coendOp_incl (g : 𝔥 ⊕ ι ⊕ ι) (W : HadicWeightRep Λ B α) (z : EntryPair W) :
    coendOp g (EntryCoend.incl W z) = EntryCoend.incl W (pairOp W g z) :=
  EntryCoend.desc_incl (isEntryNatural_pairOp g) z

theorem isEquivariant_incl (W : HadicWeightRep Λ B α) :
    IsEquivariant (coendOp (Λ := Λ) (B := B) (α := α)) ((dual W).tensorObj W)
      (EntryCoend.incl W) := fun g => by
  refine LinearMap.ext fun z => Eq.trans ?_ (coendOp_incl g W z).symm
  refine congrArg (EntryCoend.incl W) (LinearMap.congr_fun (f := generatorOp _ g)
    (g := pairOp W g) ?_ z)
  rw [← generatorMatrix_zero_one]
  exact (tensorOp_ofRep (dual W) W g 0 1).symm

variable (Λ B α) in
/-- The coend of the category of representations. -/
def coend : HadicRep Λ B α where
  M := EntryCoend Λ B α
  op := coendOp
  isHadicRep := by
    let S : Submodule ℂ⟦X⟧ (EntryCoend Λ B α) := ⨆ (W : HadicWeightRep Λ B α)
      (f : W.M →ₗ[ℂ⟦X⟧] EntryCoend Λ B α) (_ : IsEquivariant coendOp W f), LinearMap.range f
    have h : S.mkQ = 0 := EntryCoend.hom_ext fun W φ v => (Submodule.Quotient.mk_eq_zero S).2
      (Submodule.mem_iSup_of_mem ((dual W).tensorObj W) (Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (isEquivariant_incl W) ⟨φ ⊗ₜ[ℂ⟦X⟧] v, rfl⟩)))
    exact S.ker_mkQ.symm.trans (LinearMap.ker_eq_top.2 h)

instance hasRightDual_ofRep (W : HadicWeightRep Λ B α) : HasRightDual (ofRep W) :=
  ⟨ofRep (dual W)⟩

section Leg

variable (V : HadicRep Λ B α) [HasRightDual V]

/-- The pairing of the right dual with a representation. -/
def pairing : (Vᘁ : HadicRep Λ B α).M →ₗ[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ V.M :=
  TensorProduct.curry (ε_ V (Vᘁ : HadicRep Λ B α)).hom

variable {V} in
/-- The mate of an equivariant map is its transpose. -/
theorem rightAdjointMate_apply {W : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] V.M}
    (hf : IsEquivariant V.op W f) (ξ : (Vᘁ : HadicRep Λ B α).M) :
    ((ofEquivariant hf)ᘁ.hom ξ : Module.Dual ℂ⟦X⟧ W.M) = LinearMap.dualMap f (pairing V ξ) :=
  LinearMap.ext fun w => LinearMap.congr_fun (congrArg Hom.hom
    (rightAdjointMate_comp_evaluation (ofEquivariant hf))) (ξ ⊗ₜ[ℂ⟦X⟧] w)

theorem exists_leg : ∃ T : V.M →ₗ[ℂ⟦X⟧] (Vᘁ : HadicRep Λ B α).M →ₗ[ℂ⟦X⟧] EntryCoend Λ B α,
    ∀ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] V.M), IsEquivariant V.op W f →
      ∀ w, T (f w) = ((TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M).compr₂
        (EntryCoend.incl W) ∘ₗ LinearMap.dualMap f ∘ₗ pairing V).flip w :=
  V.isHadicRep.exists_desc (fun W f => ((TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M).compr₂
    (EntryCoend.incl W) ∘ₗ LinearMap.dualMap f ∘ₗ pairing V).flip) fun W W' h f _ w =>
      LinearMap.ext fun ξ => EntryCoend.isEntryNatural_incl W W' h
        (LinearMap.dualMap f (pairing V ξ)) w

/-- The coend map of a representation with a right dual, as a linear map. -/
def legMap : (Vᘁ : HadicRep Λ B α).M ⊗[ℂ⟦X⟧] V.M →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
  TensorProduct.lift (exists_leg V).choose.flip

variable {V} in
theorem legMap_tmul {W : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] V.M}
    (hf : IsEquivariant V.op W f) (ξ : (Vᘁ : HadicRep Λ B α).M) (w : W.M) :
    legMap V (ξ ⊗ₜ[ℂ⟦X⟧] f w) =
      EntryCoend.incl W (LinearMap.dualMap f (pairing V ξ) ⊗ₜ[ℂ⟦X⟧] w) :=
  LinearMap.congr_fun ((exists_leg V).choose_spec W f hf w) ξ

variable {V} in
theorem legMap_map {U W : HadicWeightRep Λ B α} (u : U.M →ₗ[ℂ⟦X⟧] (Vᘁ : HadicRep Λ B α).M)
    {f : W.M →ₗ[ℂ⟦X⟧] V.M} (hf : IsEquivariant V.op W f) (z : U.M ⊗[ℂ⟦X⟧] W.M) :
    legMap V (TensorProduct.map u f z) = EntryCoend.incl W
      (TensorProduct.map (LinearMap.dualMap f ∘ₗ pairing V ∘ₗ u) LinearMap.id z) :=
  LinearMap.congr_fun (f := legMap V ∘ₗ TensorProduct.map u f) (g := EntryCoend.incl W ∘ₗ
    TensorProduct.map (LinearMap.dualMap f ∘ₗ pairing V ∘ₗ u) LinearMap.id)
    (TensorProduct.ext' fun x w => legMap_tmul hf (u x) w) z

variable {V} in
theorem isEquivariant_dualMap_comp {U W : HadicWeightRep Λ B α}
    {u : U.M →ₗ[ℂ⟦X⟧] (Vᘁ : HadicRep Λ B α).M} (hu : IsEquivariant (Vᘁ : HadicRep Λ B α).op U u)
    {f : W.M →ₗ[ℂ⟦X⟧] V.M} (hf : IsEquivariant V.op W f) :
    IsEquivariant (ofRep (dual W)).op U (LinearMap.dualMap f ∘ₗ pairing V ∘ₗ u) := by
  have h : (ofEquivariant hf)ᘁ.hom ∘ₗ u = LinearMap.dualMap f ∘ₗ pairing V ∘ₗ u :=
    LinearMap.ext fun x => rightAdjointMate_apply hf (u x)
  exact h ▸ (ofEquivariant hf)ᘁ.isEquivariant_comp hu

/-- The coend map of a representation with a right dual. -/
def leg : Vᘁ ⊗ V ⟶ coend Λ B α where
  hom := legMap V
  comm g := (Vᘁ : HadicRep Λ B α).isHadicRep.hom_ext₂ V.isHadicRep fun U W u f hu hf x w => by
    have h₃ := (isEquivariant_map (N := ofRep W) (f' := LinearMap.id)
      (isEquivariant_dualMap_comp hu hf) fun _ => rfl).apply g (x ⊗ₜ w)
    exact (congrArg (legMap V) ((isEquivariant_map hu hf).apply g (x ⊗ₜ w)).symm).trans
      ((legMap_map u hf _).trans ((congrArg (EntryCoend.incl W) h₃).trans
        ((coendOp_incl g W _).symm.trans (congrArg (coendOp g) (legMap_tmul hf (u x) w).symm))))

variable {V} in
theorem leg_tmul {W : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] V.M}
    (hf : IsEquivariant V.op W f) (ξ : (Vᘁ : HadicRep Λ B α).M) (w : W.M) :
    (leg V).hom (ξ ⊗ₜ[ℂ⟦X⟧] f w) =
      EntryCoend.incl W (LinearMap.dualMap f (pairing V ξ) ⊗ₜ[ℂ⟦X⟧] w) :=
  legMap_tmul hf ξ w

end Leg

/-- The coend map of a weight representation is the inclusion of its entries. -/
theorem leg_ofRep (W : HadicWeightRep Λ B α) : (leg (ofRep W)).hom = EntryCoend.incl W :=
  TensorProduct.ext' fun φ w => leg_tmul (V := ofRep W) (f := LinearMap.id) (fun _ => rfl) φ w

theorem pairing_rightAdjointMate {V W : HadicRep Λ B α} [HasRightDual V] [HasRightDual W]
    (f : V ⟶ W) (ξ : (Wᘁ : HadicRep Λ B α).M) :
    pairing V (fᘁ.hom ξ) = LinearMap.dualMap f.hom (pairing W ξ) :=
  LinearMap.ext fun v => LinearMap.congr_fun (congrArg Hom.hom
    (rightAdjointMate_comp_evaluation f)) (ξ ⊗ₜ[ℂ⟦X⟧] v)

theorem leg_dinatural (V W : HadicRep Λ B α) [HasRightDual V] [HasRightDual W] (f : V ⟶ W) :
    rightAdjointMate f ▷ V ≫ leg V = Wᘁ ◁ f ≫ leg W :=
  Hom.ext <| TensorProduct.ext' fun ξ v => by
    obtain ⟨U, u, x, hu, rfl⟩ := V.isHadicRep.exists_apply_eq v
    refine (leg_tmul hu (fᘁ.hom ξ) x).trans (Eq.trans ?_
      (leg_tmul (f.isEquivariant_comp hu) ξ x).symm)
    rw [pairing_rightAdjointMate]
    rfl

variable {M : HadicRep Λ B α}

/-- Morphisms out of the coend are equal when they agree on the entries. -/
theorem coend_hom_ext {f g : coend Λ B α ⟶ M}
    (h : ∀ (V : HadicRep Λ B α) [HasRightDual V], leg V ≫ f = leg V ≫ g) : f = g :=
  Hom.ext <| EntryCoend.hom_ext fun W φ v => by
    have e := LinearMap.congr_fun (congrArg Hom.hom (h (ofRep W))) (φ ⊗ₜ[ℂ⟦X⟧] v)
    have e' := LinearMap.congr_fun (leg_ofRep W) (φ ⊗ₜ[ℂ⟦X⟧] v)
    exact (congrArg f.hom e'.symm).trans (e.trans (congrArg g.hom e'))

section Dinatural

variable {g : ∀ (V : HadicRep Λ B α) [HasRightDual V], Vᘁ ⊗ V ⟶ M}
  (hg : ∀ (V W : HadicRep Λ B α) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
    rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W)

include hg

/-- The dinaturality of a family of maps, on the representations of finite rank. -/
theorem dinatural_apply (V : HadicRep Λ B α) [HasRightDual V] {W : HadicWeightRep Λ B α}
    {f : W.M →ₗ[ℂ⟦X⟧] V.M} (hf : IsEquivariant V.op W f) (ξ : (Vᘁ : HadicRep Λ B α).M)
    (w : W.M) : (g (ofRep W)).hom (LinearMap.dualMap f (pairing V ξ) ⊗ₜ[ℂ⟦X⟧] w) =
      (g V).hom (ξ ⊗ₜ[ℂ⟦X⟧] f w) :=
  (congrArg (fun φ : Module.Dual ℂ⟦X⟧ W.M => (g (ofRep W)).hom (φ ⊗ₜ[ℂ⟦X⟧] w))
    (rightAdjointMate_apply hf ξ).symm).trans
      (LinearMap.congr_fun (congrArg Hom.hom (hg (ofRep W) V (ofEquivariant hf)))
        (ξ ⊗ₜ[ℂ⟦X⟧] w))

/-- The universal property of the coend. -/
theorem exists_leg_comp :
    ∃ h : coend Λ B α ⟶ M, ∀ (V : HadicRep Λ B α) [HasRightDual V], leg V ≫ h = g V := by
  let Φ (W : HadicWeightRep Λ B α) : EntryPair W →ₗ[ℂ⟦X⟧] M.M := (g (ofRep W)).hom
  have hΦ : IsEntryNatural Φ := fun W W' f φ v =>
    dinatural_apply hg (ofRep W') (ofHom f).comm φ v
  have hd (W : HadicWeightRep Λ B α) (z : EntryPair W) :
    EntryCoend.desc Φ (EntryCoend.incl W z) = (g (ofRep W)).hom z := EntryCoend.desc_incl hΦ z
  refine ⟨⟨EntryCoend.desc Φ, fun x => EntryCoend.hom_ext fun W φ v => ?_⟩, fun V _ =>
    Hom.ext <| TensorProduct.ext' fun ξ v => ?_⟩
  · exact (congrArg (EntryCoend.desc Φ) (coendOp_incl x W _)).trans ((hd W _).trans
      ((LinearMap.congr_fun ((g (ofRep W)).comm x) (φ ⊗ₜ[ℂ⟦X⟧] v)).trans
        (congrArg (M.op x) (hd W _).symm)))
  · obtain ⟨U, u, x, hu, rfl⟩ := V.isHadicRep.exists_apply_eq v
    exact (congrArg (EntryCoend.desc Φ) (leg_tmul hu ξ x)).trans
      ((hd U _).trans (dinatural_apply hg V hu ξ x))

end Dinatural

/-- A coend algebra is the module of the entries. -/
theorem exists_equiv_coend {b : BraidedCategory (HadicRep Λ B α)}
    (F : BraidedCategory.CoendAlgebra (HadicRep Λ B α)) :
    ∃ κ : EntryCoend Λ B α ≃ₗ[ℂ⟦X⟧] F.X.M, ∀ (W : HadicWeightRep Λ B α) (z : EntryPair W),
      κ (EntryCoend.incl W z) = (F.ι (ofRep W)).hom z := by
  obtain ⟨h, hh⟩ := exists_leg_comp F.dinatural
  obtain ⟨h', hh', -⟩ := F.universal (coend Λ B α) (fun V _ => leg V) fun V W _ _ f =>
    leg_dinatural V W f
  have h₁ : h ≫ h' = 𝟙 _ := coend_hom_ext fun V _ => by
    rw [← Category.assoc, hh, hh', Category.comp_id]
  have h₂ : h' ≫ h = 𝟙 _ := (F.universal F.X (fun V _ => F.ι V) F.dinatural).unique
    (fun V _ => by rw [← Category.assoc, hh', hh]) fun V _ => Category.comp_id _
  refine ⟨.ofLinearMap h.hom h'.hom (congrArg Hom.hom h₂) (congrArg Hom.hom h₁), fun W z => ?_⟩
  exact (congrArg h.hom (LinearMap.congr_fun (leg_ofRep W) z).symm).trans
    (LinearMap.congr_fun (congrArg Hom.hom (hh (ofRep W))) z)

/-- **The category of representations has a coend algebra**, for each braiding of the weight
representations. -/
theorem nonempty_coendAlgebra [BraidedCategory (HadicWeightRep Λ B α)] :
    Nonempty (BraidedCategory.CoendAlgebra (HadicRep Λ B α)) :=
  BraidedCategory.CoendAlgebra.nonempty_of_universal (X := coend Λ B α) (fun V _ => leg V)
    (fun M g hg => by
    obtain ⟨h, hh⟩ := exists_leg_comp hg
    exact ⟨h, hh, fun h' hh' => coend_hom_ext fun V _ => (hh' V).trans (hh V).symm⟩)
      fun V W _ _ f => leg_dinatural V W f

end FurtherTheory.HadicRep
