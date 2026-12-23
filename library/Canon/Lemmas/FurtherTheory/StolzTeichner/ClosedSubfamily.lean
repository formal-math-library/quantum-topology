import Canon.Lemmas.FurtherTheory.StolzTeichner.Families

/-!
# Closed subfamilies

A family of closed submodules of the sections of a family of topological vector spaces that is
compatible with restrictions and contains the sections that belong to it locally is again a family.

## Main definitions

* `FurtherTheory.ModuleSheaf.ClosedSub V`: the closed subfamilies of `V`.

## Main results

* `FurtherTheory.ModuleSheaf.Bilinear.IsTensor.mem`: a closed subfamily that contains the products
  is the whole tensor product.
* `FurtherTheory.ModuleSheaf.Bilinear.IsTensor.ext`,
  `FurtherTheory.ModuleSheaf.Bilinear.IsTensor.ext_baseChange`: maps out of tensor products are
  determined by their values at products.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.ModuleSheaf

variable {S T : CSManifold.{u}}

/-- A closed subfamily of a family of topological vector spaces. -/
structure ClosedSub (V : ModuleSheaf S) where
  /-- The sections that belong to it. -/
  sections : ∀ U, Submodule (S.functions U) (V.sections U)
  isClosed : ∀ U, IsClosed (sections U : Set (V.sections U))
  parity_mem : ∀ {U x}, x ∈ sections U → V.parity U x ∈ sections U
  restrict_mem : ∀ {U U' : Opens S.space} (h : U ≤ U') {x}, x ∈ sections U' →
    V.restrict h x ∈ sections U
  mem_of_restrict : ∀ {ι : Type u} (U : ι → Opens S.space) {x},
    (∀ i, V.restrict (le_iSup U i) x ∈ sections (U i)) → x ∈ sections (iSup U)

namespace ClosedSub

variable {V : ModuleSheaf S} (N : V.ClosedSub)

/-- A closed subfamily as a family. -/
def family : ModuleSheaf S where
  sections U := N.sections U
  isUniformAddGroup U := inferInstanceAs (IsUniformAddGroup (N.sections U).toAddSubgroup)
  completeSpace U := (N.isClosed U).completeSpace_coe
  locallyConvexSpace U := .induced (((N.sections U).subtype.restrictScalars ℂ).restrictScalars ℝ)
  continuous_smul U := by
    let := S.functionsTopology U
    exact continuous_induced_rng.2 ((V.continuous_smul U).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  parity U :=
    { toFun := fun x => ⟨V.parity U x.1, N.parity_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (V.parity U) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (V.parity U) c x.1) }
  parity_parity U x := Subtype.ext (V.parity_parity U x.1)
  parity_smul U a x := Subtype.ext (V.parity_smul U a x.1)
  continuous_parity U :=
    continuous_induced_rng.2 ((V.continuous_parity U).comp continuous_subtype_val)
  restrict h :=
    { toFun := fun x => ⟨V.restrict h x.1, N.restrict_mem h x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (V.restrict h) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (V.restrict h) c x.1) }
  restrict_refl U x := Subtype.ext (V.restrict_refl U x.1)
  restrict_restrict h h' x := Subtype.ext (V.restrict_restrict h h' x.1)
  restrict_smul h a x := Subtype.ext (V.restrict_smul h a x.1)
  restrict_parity h x := Subtype.ext (V.restrict_parity h x.1)
  glue U x hx := by
    obtain ⟨y, hy, hu⟩ := V.glue U (fun i => (x i).1) fun i j => congrArg Subtype.val (hx i j)
    exact ⟨⟨y, N.mem_of_restrict U fun i => (hy i).symm ▸ (x i).2⟩, fun i => Subtype.ext (hy i),
      fun z hz => Subtype.ext (hu z.1 fun i => congrArg Subtype.val (hz i))⟩
  isInducing_restrict {κ} U := by
    have hf : ∀ i : κ, Continuous (V.restrict (le_iSup U i)) := fun i => V.continuous_restrict _
    exact .of_comp (continuous_pi fun i => continuous_induced_rng.2
      ((hf i).comp continuous_subtype_val)) (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i))
          ((V.isInducing_restrict U).comp .subtypeVal)

/-- The inclusion of a closed subfamily. -/
def incl : Hom (.id S) N.family V :=
  .ofLinear (fun U => (N.sections U).subtype) (fun _ => continuous_subtype_val)
    (fun _ _ => rfl) fun _ _ => rfl

end ClosedSub

variable {V V' W : ModuleSheaf S}

/-- A bilinear map with values in a closed subfamily. -/
def Bilinear.codRestrict (b : Bilinear V V' W) (N : W.ClosedSub)
    (h : ∀ U x y, b.app U x y ∈ N.sections U) : Bilinear V V' N.family where
  app U := LinearMap.mk₂ ℂ (fun x y => ⟨b.app U x y, h U x y⟩)
    (fun _ _ _ => Subtype.ext ((b.app U).map_add₂ _ _ _))
    (fun _ _ _ => Subtype.ext ((b.app U).map_smul₂ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add (b.app U _) _ _))
    (fun _ _ _ => Subtype.ext (map_smul (b.app U _) _ _))
  continuous U := continuous_induced_rng.2 (b.continuous U)
  natural h _ _ := Subtype.ext (b.natural h _ _)
  app_smul_left U a _ _ := Subtype.ext (b.app_smul_left U a _ _)
  app_smul_right_even U a _ _ h := Subtype.ext (b.app_smul_right_even U a _ _ h)
  app_smul_right_odd U a _ _ h := Subtype.ext (b.app_smul_right_odd U a _ _ h)
  app_parity U _ _ := Subtype.ext (b.app_parity U _ _)

/-- A closed subfamily that contains the products is the whole tensor product. -/
theorem Bilinear.IsTensor.mem {m : Bilinear V V' W} (hm : m.IsTensor) (N : W.ClosedSub)
    (h : ∀ U x y, m.app U x y ∈ N.sections U) {U : Opens S.space} (w : W.sections U) :
    w ∈ N.sections U := by
  obtain ⟨L, hL, -⟩ := hm _ (m.codRestrict N h)
  have e : N.incl.comp L = .id W :=
    (hm W m).unique (fun U x y => congrArg Subtype.val (hL U x y)) fun _ _ _ => rfl
  have h' : N.incl.app U (L.app U w) = w := congrArg (fun L : Hom (.id S) W W => L.app U w) e
  exact h' ▸ (L.app U w).2

/-- Sections that agree on the members of a cover are equal. -/
theorem ext_inf (V : ModuleSheaf S) {ι : Type u} {U : ι → Opens S.space} {O : Opens S.space}
    (hO : O ≤ iSup U) {y y' : V.sections O}
    (h : ∀ i, V.restrict (inf_le_left : O ⊓ U i ≤ O) y = V.restrict inf_le_left y') : y = y' := by
  suffices ∀ O' (e : ⨆ i, O ⊓ U i = O') (y y' : V.sections O'),
      (∀ i, V.restrict ((le_iSup (O ⊓ U ·) i).trans e.le) y =
        V.restrict ((le_iSup (O ⊓ U ·) i).trans e.le) y') → y = y' from
    this O ((inf_iSup_eq O U).symm.trans (inf_eq_left.2 hO)) y y' h
  rintro _ rfl y y' h
  exact V.ext_restrict h

variable {V₁ V₁' V₂ V₂' : ModuleSheaf S}

/-- The sections on which two bilinear maps `b` and `b'` agree if the second argument is a product
by `m`. -/
def Bilinear.eqLocus (b b' : Bilinear V V' W) (m : Bilinear V₂ V₂' V') : V.ClosedSub where
  sections U :=
    { carrier := {x | ∀ (O : Opens S.space) (h : O ≤ U) y y',
        b.app O (V.restrict h x) (m.app O y y') = b'.app O (V.restrict h x) (m.app O y y')}
      add_mem' := fun hx hx' O h y y' => by
        rw [map_add, LinearMap.map_add₂, LinearMap.map_add₂, hx, hx']
      zero_mem' := fun O h y y' => by rw [map_zero, LinearMap.map_zero₂, LinearMap.map_zero₂]
      smul_mem' := fun a x hx O h y y' => by
        rw [V.restrict_smul, b.app_smul_left, b'.app_smul_left, hx] }
  isClosed U := by
    simp only [Submodule.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk,
      ofPred_forall]
    have hc (b : Bilinear V V' W) {O : Opens S.space} (h : O ≤ U) y :
        Continuous fun x => b.app O (V.restrict h x) y :=
      (b.continuous O).comp ((V.continuous_restrict h).prodMk continuous_const)
    exact isClosed_iInter fun O => isClosed_iInter fun h => isClosed_iInter fun y =>
      isClosed_iInter fun y' => isClosed_eq (hc b h _) (hc b' h _)
  parity_mem hx O h y y' := by
    have e := congrArg (W.parity O) (hx O h (V₂.parity O y) (V₂'.parity O y'))
    rwa [b.app_parity, b'.app_parity, m.app_parity, V₂.parity_parity, V₂'.parity_parity,
      ← V.restrict_parity] at e
  restrict_mem h _ hx O h' y y' := by
    rw [V.restrict_restrict]
    exact hx O _ y y'
  mem_of_restrict U x hx O h y y' := W.ext_inf h fun i => by
    rw [← b.natural, ← b'.natural, V.restrict_restrict, ← m.natural]
    exact (V.restrict_restrict inf_le_right (le_iSup U i) x) ▸ hx i (O ⊓ U i) inf_le_right _ _

/-- A bilinear map on two tensor products is determined by its values at products. -/
theorem Bilinear.IsTensor.ext {m : Bilinear V₁ V₁' V} {m' : Bilinear V₂ V₂' V'} (hm : m.IsTensor)
    (hm' : m'.IsTensor) {b b' : Bilinear V V' W} (h : ∀ U x x' y y',
      b.app U (m.app U x x') (m'.app U y y') = b'.app U (m.app U x x') (m'.app U y y')) :
    b = b' := by
  have h₁ : ∀ U x y y', b.app U x (m'.app U y y') = b'.app U x (m'.app U y y') := fun U x y y' => by
    have e := hm.mem (b.eqLocus b' m') (fun U x x' O hO y y' => by rw [← m.natural, h]) x U le_rfl
      y y'
    rwa [V.restrict_refl] at e
  have h₂ : ∀ U y x, b.swap.app U y x = b'.swap.app U y x := fun U y x => by
    have e := hm'.mem (b.swap.eqLocus b'.swap (smulBilinear V)) (fun U y y' O hO a x => by
      rw [← m'.natural]
      refine congrArg₂ (· + ·) (h₁ O _ _ _) ?_
      change b.app O _ (V'.parity O (m'.app O _ _)) = b'.app O _ (V'.parity O (m'.app O _ _))
      rw [m'.app_parity, h₁]) y U le_rfl (1 : S.functions U) x
    rw [V'.restrict_refl] at e
    exact (congrArg (b.swap.app U y) (one_smul (S.functions U) x)).symm.trans
      (e.trans (congrArg (b'.swap.app U y) (one_smul (S.functions U) x)))
  rw [← b.swap_swap, ← b'.swap_swap]
  exact congrArg Bilinear.swap
    (Bilinear.ext (funext fun U => LinearMap.ext fun y => LinearMap.ext (h₂ U y)))

/-- Maps of families over a morphism are determined by their values at products. -/
theorem Bilinear.IsTensor.ext_baseChange {f : CSManifold.Hom T S} {Z : ModuleSheaf T}
    {m : Bilinear V V' W} (hm : m.IsTensor) {φ ψ : BaseChange f W Z}
    (h : ∀ U x y, φ.app U (m.app U x y) = ψ.app U (m.app U x y)) : φ = ψ := by
  let L (φ : BaseChange f W Z) : Hom (.id S) W (directImage f Z) :=
    ⟨φ.app, φ.continuous, φ.natural, φ.app_smul, φ.app_parity⟩
  have e : L φ = L ψ := (hm _ (m.postcomp (L ψ))).unique h fun _ _ _ => rfl
  exact BaseChange.ext (congrArg Hom.app e)

end FurtherTheory.ModuleSheaf

end
