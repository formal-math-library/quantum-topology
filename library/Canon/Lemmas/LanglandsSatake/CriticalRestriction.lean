import Canon.Lemmas.LanglandsStatement.Semipurity.CriticalPieces
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# Restriction of extensions with supports to an open stratum

Let a D-module live on a closed `C` in the part of dimension `n` and let `Y` be a part of `C` with
closed complement. Extensions by the parts `O_{n'}` of the structure module with supports in a
locally closed `S` vanish for `n' ≠ n`, and those by `O_n` in a degree `q` are those with supports
in `S ∩ Y` once the rest contributes nothing up to degree `q + 1`.

## Main results

* `LanglandsSatake.bijective_extPrecomp_of_vanishBelow`: restriction to an open piece.
* `LanglandsSatake.subsingleton_ext_structureModuleOfDim_of_ne`: the other dimensions.
* `LanglandsSatake.nonempty_linearEquiv_ext_inter_of_vanishBelow`: the critical degree.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity

noncomputable section

namespace LanglandsSatake

section

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] [Linear k (SheafOfModules.{u} R)]
  {M N : SheafOfModules.{u} R} {Z O : Set T}

/-- Restriction of extensions with supports to an open piece is bijective when those with
supports in the rest vanish one degree further. -/
theorem bijective_extPrecomp_of_vanishBelow {b : ℕ} (hZ : IsLocallyClosed Z) (hO : IsOpen O)
    {hY : IsLocallyClosed (O ∩ Z)} (hrest : VanishBelow M N (b + 2) (Z \ O))
    {f : (extendByZero hY).obj M ⟶ (extendByZero hZ).obj M} (hf : IsCanonical f) :
    Function.Bijective (LanglandsStatement.extPrecomp (k := k) f N b) := by
  have hR : IsLocallyClosed (Z \ O) := hZ.inter hO.isClosed_compl.isLocallyClosed
  have := hrest hR b (by omega)
  refine ⟨injective_extPrecomp hZ hO hR hf, fun α => ?_⟩
  obtain ⟨g, hg⟩ := exists_isCanonical_of_closed hZ hR Set.sdiff_subset hO.isClosed_compl
    (Set.inter_comm _ _) M
  have hS := shortExact_of_isCanonical hf hg (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1)
    (by rw [Set.inter_comm]; exact Set.inter_union_sdiff Z O)
  have := hrest hR (b + 1) (by omega)
  exact Ext.contravariant_sequence_exact₁ hS N α (add_comm 1 b) (Subsingleton.elim _ _)

end

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {C S : Set X.left} (hC : IsClosed C)
  (hMC : IsZeroOn M ⟨Cᶜ, hC.isOpen_compl⟩) {n₀ : ℕ}
  (hn₀ : C ⊆ dimensionLocus X n₀)
include hMC hn₀

/-- A module living on a closed subset in one dimension has no extensions with supports by the
structure modules of the other dimensions. -/
theorem subsingleton_ext_structureModuleOfDim_of_ne (hS : IsLocallyClosed S) {n : ℕ}
    (hn : n ≠ n₀) (p : ℕ) :
    Subsingleton (Ext.{u} ((extendByZero hS).obj M) (structureModuleOfDim X n) p) := by
  have := vanishBelow_of_inter_of_isZeroOn (N := structureModule X) (b := p + 1) hC hMC
    (Z := (dimensionLocus X n : Set X.left) ∩ S) (by
      rw [show (dimensionLocus X n : Set X.left) ∩ S ∩ C = ∅ from
        Set.eq_empty_of_forall_notMem fun y hy =>
          hn (dimensionLocus_unique hy.1.1 (hn₀ hy.2))]
      exact vanishBelow_empty.{u})
    ((dimensionLocus X n).isOpen.isLocallyClosed.inter hS) p (Nat.lt_succ_self p)
  exact subsingleton_ext_structureModuleOfDim hS

/-- **The critical degree.** The extensions by `O_n` with supports in `S` are those by `O` with
supports in `S ∩ Y` when those with supports in the rest of `C` vanish up to one degree further. -/
theorem nonempty_linearEquiv_ext_inter_of_vanishBelow (hS : IsLocallyClosed S) {Y : Set X.left}
    (hYC : Y ⊆ C)
    (hCY : IsClosed (C \ Y)) {q : ℕ}
    (hrest : VanishBelow.{u} M (structureModule X) (q + 2) (S ∩ (C \ Y)))
    (hSY : IsLocallyClosed (S ∩ Y)) :
    Nonempty (Ext.{u} ((extendByZero hS).obj M) (structureModuleOfDim X n₀) q ≃ₗ[k]
      Ext.{u} ((extendByZero hSY).obj M) (structureModule X) q) := by
  have hSC : IsLocallyClosed (S ∩ C) := hS.inter hC.isLocallyClosed
  -- only the support is seen
  have hA : IsLocallyClosed (Cᶜ ∩ S) := hC.isOpen_compl.isLocallyClosed.inter hS
  have hB : IsLocallyClosed (S \ Cᶜ) := hS.inter hC.isOpen_compl.isClosed_compl.isLocallyClosed
  obtain ⟨a, ha⟩ :=
    exists_isCanonical_of_open hA hS Set.inter_subset_right hC.isOpen_compl rfl M
  have hBC : S \ Cᶜ = S ∩ C := Set.sdiff_compl
  obtain ⟨b, hb⟩ := exists_isCanonical_of_closed hS hSC Set.inter_subset_left hC
    (Set.inter_comm _ _) M
  have hAS := shortExact_of_isCanonical ha hb
    (Set.disjoint_left.2 fun x hx hx' => hx.1 hx'.2) (subset_antisymm
      (Set.union_subset Set.inter_subset_right Set.inter_subset_left) fun x hx =>
        (em (x ∈ C)).elim (fun h => Or.inr ⟨hx, h⟩) fun h => Or.inl ⟨h, hx⟩)
  have : IsIso b := hAS.isIso_g_iff.2 (isZero_extendByZero_of_isZeroOn hMC hA Set.inter_subset_left)
  let e₁ : Ext.{u} ((extendByZero hS).obj M) (structureModuleOfDim X n₀) q ≃ₗ[k]
      Ext.{u} ((extendByZero hSC).obj M) (structureModuleOfDim X n₀) q :=
    LinearEquiv.ofLinearMap (LanglandsStatement.extPrecomp (inv b) _ q)
      (LanglandsStatement.extPrecomp b _ q)
      (LinearMap.ext fun β => by
        simp [LanglandsStatement.extPrecomp, Ext.mk₀_comp_mk₀_assoc])
      (LinearMap.ext fun β => by
        simp [LanglandsStatement.extPrecomp, Ext.mk₀_comp_mk₀_assoc])
  obtain ⟨e₂⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (M := M) hSC
    (Set.inter_subset_right.trans hn₀) q
  -- restriction to the stratum
  have hO : IsOpen (C \ Y)ᶜ := hCY.isOpen_compl
  have heq : (C \ Y)ᶜ ∩ (S ∩ C) = S ∩ Y :=
    Set.ext fun y => ⟨fun h => ⟨h.2.1, by_contra fun hy => h.1 ⟨h.2.2, hy⟩⟩,
      fun h => ⟨fun h' => h'.2 h.2, h.1, hYC h.2⟩⟩
  have hTop : IsLocallyClosed ((C \ Y)ᶜ ∩ (S ∩ C)) := hO.isLocallyClosed.inter hSC
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hTop hSC Set.inter_subset_right hO rfl M
  have hRC : (S ∩ C) \ (C \ Y)ᶜ = S ∩ (C \ Y) :=
    Set.ext fun y => ⟨fun h => ⟨h.1.1, not_not.1 h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h' h.2⟩⟩
  obtain ⟨e₃⟩ : Nonempty (Ext.{u} ((extendByZero hSC).obj M) (structureModule X) q ≃ₗ[k]
      Ext.{u} ((extendByZero hTop).obj M) (structureModule X) q) :=
    ⟨LinearEquiv.ofBijective (LanglandsStatement.extPrecomp f (structureModule X) q)
      (bijective_extPrecomp_of_vanishBelow hSC hO (hRC.symm ▸ hrest) hf)⟩
  clear f hf
  revert e₃ hTop
  rw [heq]
  exact fun hTop e₃ => ⟨e₁.trans (e₂.trans e₃)⟩

end LanglandsSatake
