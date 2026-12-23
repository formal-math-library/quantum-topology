import Canon.FurtherTheory.StolzTeichner.FermionicTwist.Pairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnitFamily

/-!
# Bimodules over a Clifford algebra

An even element of a bimodule over the Clifford algebra of a collar that commutes with the spinors
commutes with the algebra.

## Main definitions

* `FurtherTheory.ModuleSheaf.prod V W`: the direct sum of two families.
* `FurtherTheory.ModuleSheaf.Bilinear.extension m l r`: the extension of an algebra by a bimodule.

## Main results

* `FurtherTheory.Collar.IsCliffordAlgebra.commute`: elements that commute with the spinors.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{u}}

namespace ModuleSheaf

/-- The direct sum of two families. -/
def prod (V W : ModuleSheaf S) : ModuleSheaf S where
  sections U := V.sections U × W.sections U
  continuous_smul U := by
    let := S.functionsTopology U
    exact ((V.continuous_smul U).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      ((W.continuous_smul U).comp (continuous_fst.prodMk continuous_snd.snd))
  parity U := (V.parity U).prodMap (W.parity U)
  parity_parity U x := Prod.ext (V.parity_parity U x.1) (W.parity_parity U x.2)
  parity_smul U a x := Prod.ext (V.parity_smul U a x.1) (W.parity_smul U a x.2)
  continuous_parity U := (V.continuous_parity U).prodMap (W.continuous_parity U)
  restrict h := (V.restrict h).prodMap (W.restrict h)
  restrict_refl U x := Prod.ext (V.restrict_refl U x.1) (W.restrict_refl U x.2)
  restrict_restrict h h' x :=
    Prod.ext (V.restrict_restrict h h' x.1) (W.restrict_restrict h h' x.2)
  restrict_smul h a x := Prod.ext (V.restrict_smul h a x.1) (W.restrict_smul h a x.2)
  restrict_parity h x := Prod.ext (V.restrict_parity h x.1) (W.restrict_parity h x.2)
  glue U x hx := by
    obtain ⟨y, hy, hu⟩ := V.glue U (fun i => (x i).1) fun i j => congrArg Prod.fst (hx i j)
    obtain ⟨z, hz, hv⟩ := W.glue U (fun i => (x i).2) fun i j => congrArg Prod.snd (hx i j)
    exact ⟨(y, z), fun i => Prod.ext (hy i) (hz i), fun w hw => Prod.ext
      (hu w.1 fun i => congrArg Prod.fst (hw i)) (hv w.2 fun i => congrArg Prod.snd (hw i))⟩
  isInducing_restrict {κ} U := by
    have h := (V.isInducing_restrict U).prodMap (W.isInducing_restrict U)
    have hV : ∀ i : κ, Continuous (V.restrict (le_iSup U i)) := fun i =>
      (continuous_apply i).comp (V.isInducing_restrict U).continuous
    have hW : ∀ i : κ, Continuous (W.restrict (le_iSup U i)) := fun i =>
      (continuous_apply i).comp (W.isInducing_restrict U).continuous
    have hg : Continuous fun x : ∀ i, V.sections (U i) × W.sections (U i) =>
        (fun i => (x i).1, fun i => (x i).2) :=
      (continuous_pi fun i => (continuous_apply i).fst).prodMk
        (continuous_pi fun i => (continuous_apply i).snd)
    exact .of_comp (continuous_pi fun i => (hV i).prodMap (hW i)) hg h

variable {V W : ModuleSheaf S}

/-- The multiplication of the extension of an algebra by a bimodule, on which the product is
zero. -/
def Bilinear.extension (m : Bilinear V V V) (l : Bilinear V W W) (r : Bilinear W V W) :
    Bilinear (V.prod W) (V.prod W) (V.prod W) where
  app U := LinearMap.mk₂ ℂ
    (fun x y => (m.app U x.1 y.1, l.app U x.1 y.2 + r.app U x.2 y.1))
    (fun _ _ _ => Prod.ext ((m.app U).map_add₂ _ _ _)
      ((congrArg₂ (· + ·) ((l.app U).map_add₂ _ _ _) ((r.app U).map_add₂ _ _ _)).trans
        (add_add_add_comm _ _ _ _)))
    (fun _ _ _ => Prod.ext ((m.app U).map_smul₂ _ _ _)
      ((congrArg₂ (· + ·) ((l.app U).map_smul₂ _ _ _) ((r.app U).map_smul₂ _ _ _)).trans
        (smul_add _ _ _).symm))
    (fun _ _ _ => Prod.ext (map_add (m.app U _) _ _)
      ((congrArg₂ (· + ·) (map_add (l.app U _) _ _) (map_add (r.app U _) _ _)).trans
        (add_add_add_comm _ _ _ _)))
    (fun _ _ _ => Prod.ext (map_smul (m.app U _) _ _)
      ((congrArg₂ (· + ·) (map_smul (l.app U _) _ _) (map_smul (r.app U _) _ _)).trans
        (smul_add _ _ _).symm))
  continuous U := ((m.continuous U).comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
    (((l.continuous U).comp (continuous_fst.fst.prodMk continuous_snd.snd)).add
      ((r.continuous U).comp (continuous_fst.snd.prodMk continuous_snd.fst)))
  natural h _ _ := Prod.ext (m.natural h _ _)
    ((congrArg₂ (· + ·) (l.natural h _ _) (r.natural h _ _)).trans (map_add _ _ _).symm)
  app_smul_left U a _ _ := Prod.ext (m.app_smul_left U a _ _)
    ((congrArg₂ (· + ·) (l.app_smul_left U a _ _) (r.app_smul_left U a _ _)).trans
      (smul_add a _ _).symm)
  app_smul_right_even U a _ _ h := Prod.ext (m.app_smul_right_even U a _ _ h)
    ((congrArg₂ (· + ·) (l.app_smul_right_even U a _ _ h) (r.app_smul_right_even U a _ _ h)).trans
      (smul_add a _ _).symm)
  app_smul_right_odd U a _ _ h := Prod.ext (m.app_smul_right_odd U a _ _ h)
    ((congrArg₂ (· + ·) (l.app_smul_right_odd U a _ _ h) (r.app_smul_right_odd U a _ _ h)).trans
      (smul_add a _ _).symm)
  app_parity U _ _ := Prod.ext (m.app_parity U _ _)
    ((map_add (W.parity U) _ _).trans (congrArg₂ (· + ·) (l.app_parity U _ _) (r.app_parity U _ _)))

end ModuleSheaf

namespace Collar

variable {Y : Collar S} {V W : ModuleSheaf S} {m : Bilinear V V V} {e : V.sections ⊤}
  {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤} {l : Bilinear V W W} {r : Bilinear W V W}

/-- An even element of a bimodule over a Clifford algebra that commutes with the spinors commutes
with the algebra. -/
theorem IsCliffordAlgebra.commute (h : Y.IsCliffordAlgebra m e j)
    (one : ∀ x, l.app ⊤ e x = x ∧ r.app ⊤ x e = x)
    (left : ∀ a b x, l.app ⊤ (m.app ⊤ a b) x = l.app ⊤ a (l.app ⊤ b x))
    (right : ∀ x a b, r.app ⊤ x (m.app ⊤ a b) = r.app ⊤ (r.app ⊤ x a) b)
    (assoc : ∀ a x b, l.app ⊤ a (r.app ⊤ x b) = r.app ⊤ (l.app ⊤ a x) b) {x : W.sections ⊤}
    (hx : W.parity ⊤ x = x) (hj : ∀ a, l.app ⊤ (j a) x = r.app ⊤ x (j a)) (a : V.sections ⊤) :
    l.app ⊤ a x = r.app ⊤ x a := by
  have hm : Y.IsCliffordMap (m.extension l r) (e, (0 : W.sections ⊤))
      (LinearMap.inl ℂ (V.sections ⊤) (W.sections ⊤) ∘ₗ j) := by
    obtain ⟨-, ⟨h₁, h₂, h₃, h₄, h₅⟩, -⟩ := h
    refine ⟨fun x y z => Prod.ext (h₁ _ _ _) ?_, fun x => ⟨Prod.ext (h₂ _).1 ?_,
      Prod.ext (h₂ _).2 ?_⟩, ?_, fun a => Prod.ext (h₄ a) ((map_zero (W.parity ⊤)).trans
        neg_zero.symm), fun a b w hw => Prod.ext (h₅ a b w hw) ?_⟩
    · change l.app ⊤ (m.app ⊤ x.1 y.1) z.2 + r.app ⊤ (l.app ⊤ x.1 y.2 + r.app ⊤ x.2 y.1) z.1 =
        l.app ⊤ x.1 (l.app ⊤ y.1 z.2 + r.app ⊤ y.2 z.1) + r.app ⊤ x.2 (m.app ⊤ y.1 z.1)
      rw [left, LinearMap.map_add₂, map_add, assoc, right, add_assoc]
    · change l.app ⊤ e x.2 + r.app ⊤ 0 x.1 = x.2
      rw [(one _).1, LinearMap.map_zero₂, add_zero]
    · change l.app ⊤ x.1 0 + r.app ⊤ x.2 e = x.2
      rw [(one _).2, map_zero, zero_add]
    · let _ := (Y.core.functionsTopology ⊤).induced (Subtype.val (p := (· ∈ Y.core.oddFunctions ⊤)))
      exact h₃.prodMk continuous_const
    · change l.app ⊤ (j a) 0 + r.app ⊤ 0 (j b) + (l.app ⊤ (j b) 0 + r.app ⊤ 0 (j a)) = w • 0
      simp only [map_zero, LinearMap.zero_apply, add_zero, smul_zero]
  have hx' : ∀ U, W.parity U (W.restrict le_top x) = W.restrict le_top x := fun U => by
    rw [← W.restrict_parity, hx]
  let L₁ : Hom (.id S) V (V.prod W) := .ofLinear (fun U => LinearMap.inl (S.functions U) _ _)
    (fun U => continuous_id.prodMk continuous_const)
      (fun h x => Prod.ext rfl (map_zero (W.restrict h)).symm)
        fun U x => Prod.ext rfl (map_zero (W.parity U)).symm
  let L₂ : Hom (.id S) V (V.prod W) := .ofLinear (fun U => LinearMap.prod LinearMap.id
      { toFun := fun a => l.app U a (W.restrict le_top x) - r.app U (W.restrict le_top x) a
        map_add' := fun a b => by rw [LinearMap.map_add₂, map_add, add_sub_add_comm]
        map_smul' := fun c a => by
          rw [l.app_smul_left, r.app_smul_right (hx' U), RingHom.id_apply, smul_sub] })
    (fun U => continuous_id.prodMk (((l.continuous U).comp (continuous_id.prodMk
      continuous_const)).sub ((r.continuous U).comp (continuous_const.prodMk continuous_id))))
    (fun {U U'} h a => Prod.ext rfl (by
      change l.app U (V.restrict h a) (W.restrict le_top x) -
        r.app U (W.restrict le_top x) (V.restrict h a) = W.restrict h
          (l.app U' a (W.restrict le_top x) - r.app U' (W.restrict le_top x) a)
      rw [map_sub, ← l.natural, ← r.natural, W.restrict_restrict]))
    fun U a => Prod.ext rfl (by
      change l.app U (V.parity U a) (W.restrict le_top x) -
        r.app U (W.restrict le_top x) (V.parity U a) = W.parity U
          (l.app U a (W.restrict le_top x) - r.app U (W.restrict le_top x) a)
      rw [map_sub, l.app_parity, r.app_parity, hx'])
  have hL : ∀ a, L₂.app ⊤ a = (a, l.app ⊤ a x - r.app ⊤ x a) := fun a => by
    change (a, l.app ⊤ a (W.restrict le_top x) - r.app ⊤ (W.restrict le_top x) a) = _
    rw [W.restrict_refl]
  have e₁ : L₁ = L₂ := (h.2.2 _ _ _ hm).unique ⟨rfl, fun a b => Prod.ext rfl ?_, fun a => rfl⟩
    ⟨(hL e).trans (Prod.ext rfl ?_), fun a b => ?_, fun a => (hL _).trans (Prod.ext rfl ?_)⟩
  · exact (sub_eq_zero.1 ((congrArg Prod.snd (hL a)).symm.trans
      (congrArg (fun L => (L.app ⊤ a).2) e₁.symm)))
  · change 0 = l.app ⊤ a 0 + r.app ⊤ 0 b
    rw [map_zero, LinearMap.map_zero₂, add_zero]
  · exact sub_eq_zero.2 ((one x).1.trans (one x).2.symm)
  · refine (hL _).trans (Eq.trans ?_ (congrArg₂ (fun a b : V.sections ⊤ × W.sections ⊤ =>
      (m.extension l r).app ⊤ a b) (hL a) (hL b)).symm)
    refine Prod.ext rfl ?_
    change l.app ⊤ (m.app ⊤ a b) x - r.app ⊤ x (m.app ⊤ a b) =
      l.app ⊤ a (l.app ⊤ b x - r.app ⊤ x b) + r.app ⊤ (l.app ⊤ a x - r.app ⊤ x a) b
    rw [left, right, map_sub, LinearMap.map_sub₂, assoc, sub_add_sub_cancel]
  · exact sub_eq_zero.2 (hj a)

end Collar

end FurtherTheory

end
