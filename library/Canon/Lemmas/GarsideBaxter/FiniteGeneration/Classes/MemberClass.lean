import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.CocycleModule
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.SplicedExtension
import Canon.Lemmas.RingTheory.RegularQuotientExt.Iterate

/-!
# The class of a member of a central family from a one-cocycle

Let `B` be the quotient of the enveloping algebra of `L` by a central regular family.  A cocycle
of `L` with values in the first term of a two step extension whose extension is killed by all
members but one turns the spliced class into the class of that member, pushed out along the value
of the member at the new vector.

## Main statements

* `GarsideBaxter.FiniteGeneration.memberClass_comp_eq_spliced`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits CentralRegular
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k L B : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Ring B] [Algebra k B]

/-- The representation of `L` on a module over a quotient of its enveloping algebra. -/
abbrev quotientRep (π : UniversalEnvelopingAlgebra k L →ₐ[k] B) (J : ModuleCat.{u} B) :
    L →ₗ⁅k⁆ Module.End k J :=
  (UniversalEnvelopingAlgebra.lift k).symm ((Algebra.lsmul k k J).comp π)

/-- The lift of `quotientRep` is the action. -/
theorem lift_quotientRep (π : UniversalEnvelopingAlgebra k L →ₐ[k] B) (J : ModuleCat.{u} B)
    (a : UniversalEnvelopingAlgebra k L) (x : J) :
    UniversalEnvelopingAlgebra.lift k (quotientRep π J) a x = π a • x := by
  rw [quotientRep, Equiv.apply_symm_apply]
  rfl

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {f : ι → Subalgebra.center k (UniversalEnvelopingAlgebra k L)}
  {π : UniversalEnvelopingAlgebra k L →ₐ[k] B} (hreg : IsRegularFamily f)
  (hπ : IsQuotientBy f π Finset.univ) {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X) [Epi g]
  {W J₀ Z J₁ Y : ModuleCat.{u} B}
  {f₁ : W ⟶ J₀} {g₁ : J₀ ⟶ Z} {w₁ : f₁ ≫ g₁ = 0}
  {f₂ : Z ⟶ J₁} {g₂ : J₁ ⟶ Y} {w₂ : f₂ ≫ g₂ = 0}

include hπ in
/-- **The spliced class is the class of the member `i`** pushed out along its value at the new
vector of the extension of a cocycle. -/
theorem memberClass_comp_eq_spliced (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) (u : X ⟶ Y) {h : L →ₗ[k] J₀}
    (hh : ∀ x y, quotientRep π J₀ x (h y) - quotientRep π J₀ y (h x) = h ⁅x, y⁆)
    (hε : ∀ a, g (π a) = 0 → UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ Module.End k k) a 1 = 0)
    (j : J₁) (hj : g₂ j = u (g (1 : B)))
    (hΦ : ∀ x, f₂ (g₁ (h x)) = π (UniversalEnvelopingAlgebra.ι k x) • j)
    (i : ι) (hother : ∀ m, m ≠ i →
      UniversalEnvelopingAlgebra.lift k (cocycleExtension (quotientRep π J₀) h hh) (f m) (0, 1) = 0)
    (w : X ⟶ W) (hw : UniversalEnvelopingAlgebra.lift k (cocycleExtension (quotientRep π J₀) h hh)
      (f i) (0, 1) = (f₁ (w (g (1 : B))), 0)) :
    (memberClass g hreg hπ (Finset.mem_univ i)).comp (Ext.mk₀ w) (add_zero 2) =
      (Ext.mk₀ u).comp (h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2)) (zero_add 2) := by
  let ρ₀ := quotientRep π J₀
  let G := UniversalEnvelopingAlgebra.lift k (cocycleExtension ρ₀ h hh)
  let t := Finset.univ.erase i
  have hsplit : ∀ a (q : J₀ × k), G a q = (π a • q.1, 0) + q.2 • G a (0, 1) := fun a q => by
    rw [show q = (q.1, (0 : k)) + q.2 • ((0 : J₀), (1 : k)) by simp, map_add, map_smul,
      lift_cocycleExtension_inl, lift_quotientRep]
    simp
  have hker : ∀ a ∈ centralSpan f t, G a = 0 := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      refine LinearMap.ext fun q => ?_
      rw [hsplit, centralSpan_le hπ subset_rfl
          (Ideal.subset_span ⟨m, Finset.mem_univ m, rfl⟩),
        show G (f m) (0, 1) = 0 from hother m (Finset.ne_of_mem_erase hm)]
      simp
    | zero => exact map_zero G
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
  let F : UniversalEnvelopingAlgebra k L ⧸ centralSpan f t →+* Module.End k (J₀ × k) :=
    Ideal.Quotient.lift (centralSpan f t) G.toRingHom hker
  let E : ModuleCat.{u} (UniversalEnvelopingAlgebra k L ⧸ centralSpan f t) :=
    (ModuleCat.restrictScalars F).obj (ModuleCat.of (Module.End k (J₀ × k)) (J₀ × k))
  let q : UniversalEnvelopingAlgebra k L ⧸ centralSpan f t →+* B :=
    (lift hπ (Finset.erase_subset i Finset.univ)).toRingHom
  let inc : (ModuleCat.restrictScalars q).obj J₀ ⟶ E := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars q).obj J₀) (Y := E)
    { toFun := fun x => ((x : J₀), (0 : k))
      map_add' := fun x y => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun a x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        show ((π a • (show J₀ from x)), (0 : k)) = G a ((show J₀ from x), 0)
        rw [lift_cocycleExtension_inl, lift_quotientRep] }
  let Φ₀ : J₀ × k →ₗ[k] J₁ :=
    (show J₀ →ₗ[k] J₁ from ((f₂.hom.comp g₁.hom).restrictScalars k)).coprod
      (LinearMap.toSpanSingleton k J₁ j)
  have hΦ₀ : ∀ a v, Φ₀ (G a v) = π a • Φ₀ v := fun a v => by
    rw [← lift_quotientRep π J₁]
    refine lift_apply_map _ _ Φ₀ (fun x v => ?_) a v
    show f₂ (g₁ (ρ₀ x v.1 + v.2 • h x)) + (0 : k) • j =
      π (UniversalEnvelopingAlgebra.ι k x) • (f₂ (g₁ v.1) + v.2 • j)
    rw [zero_smul, add_zero, map_add, map_add, smul_add, smul_comm]
    congr 1
    · show f₂ (g₁ (π (UniversalEnvelopingAlgebra.ι k x) • v.1)) = _
      rw [map_smul, map_smul]
    · rw [← hΦ]
      exact map_smul (f₂.hom.comp g₁.hom |>.restrictScalars k) v.2 (h x)
  let Φ : E ⟶ (ModuleCat.restrictScalars q).obj J₁ := ModuleCat.ofHom
    (X := E) (Y := (ModuleCat.restrictScalars q).obj J₁)
    { toFun := fun v => Φ₀ v
      map_add' := fun a b => map_add Φ₀ a b
      map_smul' := fun a v => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact hΦ₀ a v }
  refine classTwo_comp_eq_spliced_of_module _ g h₁ h₂ u inc
    (fun x y hxy => congrArg Prod.fst hxy) ((0 : J₀), (1 : k)) (fun a => ?_) Φ (fun x => ?_) ?_ w ?_
  · obtain ⟨a, ha⟩ := a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨(G a (0, 1)).1, ?_⟩
    show ((G a (0, 1)).1, (0 : k)) = G a (0, 1)
    refine Prod.ext rfl ?_
    rw [lift_cocycleExtension_snd]
    exact (hε a ha).symm
  · show f₂ (g₁ _) + (0 : k) • j = _
    rw [zero_smul, add_zero]
    rfl
  · show g₂ (f₂ (g₁ 0) + (1 : k) • j) = _
    rw [map_zero, map_zero, zero_add, one_smul, hj]
  · exact hw.symm

end GarsideBaxter.FiniteGeneration
