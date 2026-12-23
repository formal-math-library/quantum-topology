import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ClopenSummand
import Canon.Lemmas.LanglandsStatement.Semipurity.CoverVanishing

/-!
# Vanishing of compactly supported cohomology part by part

A D-module zero on an open has zero extensions by zero from inside it, so extensions with supports
only see where it lives. On a smooth scheme the part of each dimension is open and closed, so the
extensions by the part `O_n` of `O` with supports inside that part are those by `O`, and vanish
with supports outside it. Hence compactly supported cohomology vanishes in a degree once, for each
`n`, the extensions by `O` in the complementary degree with supports in the trace of the subset on
the part of dimension `n` vanish.

## Main results

* `Semipurity.vanishBelow_of_inter_of_isZeroOn`: reduction to where the module lives.
* `Semipurity.nonempty_linearEquiv_ext_structureModuleOfDim`: extensions by `O_n` and by `O`.
* `Semipurity.subsingleton_compactDeRham_of_ext`: the vanishing.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

noncomputable section

namespace Semipurity

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {V : X.left.Opens}

/-- A module zero on an open has stalk zero at its points. -/
theorem isZero_stalkAb_of_isZeroOn (h : IsZeroOn M V) {x : X.left} (hx : x ∈ V) :
    IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M) := by
  refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun t => ?_)
  obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
  have h0 : M.val.presheaf.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op s = 0 :=
    (h (W ⊓ V) inf_le_right).elim _ _
  refine (TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE inf_le_left) x
    (show x ∈ W ⊓ V from ⟨hW, hx⟩) s).symm.trans ?_
  exact (congrArg _ h0).trans (map_zero _)

/-- A module zero on an open has zero extensions by zero from inside it. -/
theorem isZero_extendByZero_of_isZeroOn (h : IsZeroOn M V) {P : Set X.left}
    (hP : IsLocallyClosed P) (hPV : P ⊆ V) : IsZero ((extendByZero hP).obj M) :=
  isZero_of_stalkAb _ fun x => by
    by_cases hx : x ∈ P
    · exact (isZero_stalkAb_of_isZeroOn h (hPV hx)).of_iso (stalkExtendByZeroIso hP M hx)
    · exact isZero_stalkAb_extendByZero hP M hx

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {b : ℕ}

/-- A module zero on an open has no extensions with supports inside it. -/
theorem vanishBelow_of_isZeroOn (h : IsZeroOn M V) {P : Set X.left} (hPV : P ⊆ V) :
    VanishBelow M N b P := fun hP q _ => subsingleton_of_forall_eq 0 fun α => by
  rw [← Ext.mk₀_id_comp α, (isZero_extendByZero_of_isZeroOn h hP hPV).eq_of_src (𝟙 _) 0,
    Ext.mk₀_zero, Ext.zero_comp]

/-- Extensions with supports only see the closed subset the module lives on. -/
theorem vanishBelow_of_inter_of_isZeroOn {C : Set X.left} (hC : IsClosed C)
    (h : IsZeroOn M ⟨Cᶜ, hC.isOpen_compl⟩) {Z : Set X.left}
    (hZC : VanishBelow M N b (Z ∩ C)) : VanishBelow M N b Z :=
  VanishBelow.of_open_closed hC.isOpen_compl (vanishBelow_of_isZeroOn h Set.inter_subset_left)
    (by rwa [Set.sdiff_compl])

end

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- On a smooth scheme the part of each dimension is closed. -/
theorem isClosed_dimensionLocus (n : ℕ) : IsClosed (dimensionLocus X n : Set X.left) :=
  isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
    exact ⟨V, fun y hy hyn => hx (dimensionLocus_unique (hV hy).2 hyn ▸ (hV hxV).2), V.isOpen,
      hxV⟩)

/-- The complement of the part of a dimension. -/
theorem exists_opens_compl_dimensionLocus (n : ℕ) :
    ∃ U : X.left.Opens, Disjoint (dimensionLocus X n) U ∧ dimensionLocus X n ⊔ U = ⊤ :=
  ⟨⟨(dimensionLocus X n : Set X.left)ᶜ, (isClosed_dimensionLocus n).isOpen_compl⟩,
    disjoint_iff.2 (Opens.ext (Set.inter_compl_self _)), Opens.ext (Set.union_compl_self _)⟩

variable {P : Set X.left} (hP : IsLocallyClosed P)

/-- Inside the part of dimension `n` the extensions by `O_n` with supports are those by `O`. -/
theorem nonempty_linearEquiv_ext_structureModuleOfDim {n : ℕ} (hPn : P ⊆ dimensionLocus X n)
    (q : ℕ) : Nonempty (Ext.{u} ((extendByZero hP).obj M) (structureModuleOfDim X n) q ≃ₗ[k]
      Ext.{u} ((extendByZero hP).obj M) (structureModule X) q) := by
  obtain ⟨U, hd, hc⟩ := exists_opens_compl_dimensionLocus (X := X) n
  exact ⟨LinearEquiv.ofBijective
    ((Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).postcompOfLinear k _
      (add_zero q))
    (bijective_comp_sectionsSupportedInι hd hc
      (fun x hx => isZero_stalkAb_extendByZero hP M fun hxP => hx (hPn hxP)) _ q)⟩

/-- Outside the part of dimension `n` there are no extensions by `O_n` with supports. -/
theorem subsingleton_ext_structureModuleOfDim_of_disjoint {n : ℕ}
    (hPn : Disjoint P (dimensionLocus X n)) (q : ℕ) :
    Subsingleton (Ext.{u} ((extendByZero hP).obj M) (structureModuleOfDim X n) q) := by
  obtain ⟨U, hd, hc⟩ := exists_opens_compl_dimensionLocus (X := X) n
  exact subsingleton_of_forall_eq 0 (ext_eq_zero_of_disjoint_stalks hd hc
    (fun x hx => isZero_stalkAb_extendByZero hP M fun hxP => Set.disjoint_left.1 hPn hxP hx) q _
    fun x hx => isZero_stalkAb_sectionsSupportedIn _ hx)

/-- Extensions by `O_n` with supports vanish when those by `O` do with supports in the trace on
the part of dimension `n`. -/
theorem subsingleton_ext_structureModuleOfDim {n q : ℕ}
    [Subsingleton (Ext.{u}
      ((extendByZero ((dimensionLocus X n).isOpen.isLocallyClosed.inter hP)).obj M)
      (structureModule X) q)] :
    Subsingleton (Ext.{u} ((extendByZero hP).obj M) (structureModuleOfDim X n) q) := by
  have hO := (dimensionLocus X n).isOpen
  have hY : IsLocallyClosed ((dimensionLocus X n : Set X.left) ∩ P) := hO.isLocallyClosed.inter hP
  have hR : IsLocallyClosed (P \ dimensionLocus X n) :=
    hP.inter hO.isClosed_compl.isLocallyClosed
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hY hP Set.inter_subset_right hO rfl M
  obtain ⟨g, hg⟩ :=
    exists_isCanonical_of_closed hP hR Set.sdiff_subset hO.isClosed_compl (Set.inter_comm _ _) M
  have hS := shortExact_of_isCanonical hf hg (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1)
    (by rw [Set.inter_comm]; exact Set.inter_union_sdiff P (dimensionLocus X n))
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (M := M) hY Set.inter_subset_left q
  have := e.toEquiv.subsingleton
  have := subsingleton_ext_structureModuleOfDim_of_disjoint (M := M) hR
    (n := n) disjoint_sdiff_self_left q
  refine subsingleton_of_forall_eq 0 fun α => ?_
  obtain ⟨α', rfl⟩ := Ext.contravariant_sequence_exact₂ hS _ α (Subsingleton.elim _ _)
  rw [Subsingleton.elim α' 0, Ext.comp_zero]

variable [CharZero k] [IsProper X.hom]

/-- **Vanishing of compactly supported cohomology.** If for each `n` the extensions by `O` with
supports in the trace on the part of dimension `n` vanish in degree `n - j`, the cohomology of the
subset in degree `j` vanishes. -/
theorem subsingleton_compactDeRham_of_ext (j : ℤ)
    (h : ∀ n q : ℕ, (q : ℤ) = n - j → Subsingleton (Ext.{u}
      ((extendByZero ((dimensionLocus X n).isOpen.isLocallyClosed.inter hP)).obj M)
      (structureModule X) q)) :
    Subsingleton ((compactDeRham X hP j).obj M) := by
  refine ⟨fun φ ψ => funext fun n => Subtype.ext (LinearMap.ext fun a => ?_)⟩
  obtain rfl : a = 0 := funext fun m => by
    have := h n m.1 m.2
    exact (subsingleton_ext_structureModuleOfDim (M := M) hP).elim _ _
  exact (map_zero _).trans (map_zero _).symm

end Semipurity
