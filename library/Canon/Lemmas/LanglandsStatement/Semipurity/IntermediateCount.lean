import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.LanglandsStatement.Semipurity.CompactFinrank
import Canon.Lemmas.LanglandsStatement.Semipurity.DeltaCount
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# Compactly supported cohomology of an intermediate extension in the critical degree

Let `M` live on a closed `C` and be a delta module near a locally closed part `Y` of it with closed
complement, as the intermediate extension of the structure sheaf of `Y` is. If a locally closed
`S` meets `Y` in dimension at most `e` and the rest of `C` contributes nothing, the compactly
supported cohomology on `S` in degree `2 e - dim Y` has dimension at most the number of points of
`S ∩ Y` whose closures meet `S ∩ C` in dimension at least `e`.

## Main results

* `Semipurity.exists_hasDeltaChart_of_isIntermediateExtensionOfStructure`: the delta charts.
* `Semipurity.exists_finrank_compactDeRham_le_card`: the bound.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology Opposite
  DerivedGeometry ClassicalLanglands LanglandsStatement

noncomputable section

namespace Semipurity

attribute [local instance] sectionsAlgebra operatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y : Set X.left}

/-- An intermediate extension of the structure sheaf of `Y` has delta charts along `Y` cut out by
at most as many coordinates as the codimension of `Y`. -/
theorem exists_hasDeltaChart_of_isIntermediateExtensionOfStructure [QuasiCompact X.hom]
    (hM : IsIntermediateExtensionOfStructure X Y M) (hY : IsLocallyClosed Y)
    (hYi : IsIrreducible Y) {n d : ℕ} (hn : Y ⊆ dimensionLocus X n)
    (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim Y) {x : X.left} (hx : x ∈ Y) :
    ∃ (U : X.left.Opens) (s : ℕ), x ∈ U ∧ s + d ≤ n ∧ HasDeltaChart M Y n s U := by
  obtain ⟨V, hV, n', c, S, hxV, hiff, hE⟩ := hM.2.2.2 x hx
  obtain rfl : n' = n := coordinateSystem_card_eq hV c hxV (hn hx)
  refine ⟨V, S.ncard, hxV, ?_, hV, c, S, rfl,
    fun i hi => Set.disjoint_left.2 fun y hy hyi =>
      (hiff y (X.left.basicOpen_le _ hyi)).1 hy i hi hyi, hE⟩
  have hcl : IsIrreducible (closure Y) := hYi.closure
  let η := hcl.genericPoint
  have hgen : closure ({η} : Set X.left) = closure Y :=
    (hcl.isGenericPoint_genericPoint isClosed_closure).def
  have hηO : ∀ O : Set X.left, IsOpen O → (O ∩ Y).Nonempty → η ∈ O := fun O hO ⟨y, hyO, hy⟩ =>
    (specializes_iff_mem_closure.2 (hgen.ge (subset_closure hy))).mem_open hO hyO
  have hηY : η ∈ Y := coborder_inter_closure.subset
    ⟨hηO _ hY.isOpen_coborder ⟨x, subset_coborder hx, hx⟩, hgen ▸ subset_closure rfl⟩
  have hVY : (V : Set X.left) ∩ Y = (V : Set X.left) ∩ closure {η} := by
    rw [hgen]
    refine subset_antisymm (Set.inter_subset_inter_right _ subset_closure) fun y ⟨hyV, hy⟩ =>
      ⟨hyV, (hiff y hyV).2 fun i hi hyi => ?_⟩
    obtain ⟨z, hzi, hz⟩ := mem_closure_iff.1 hy _ (X.left.basicOpen (c.coord i)).isOpen hyi
    exact (hiff z (X.left.basicOpen_le _ hzi)).1 hz i hi hzi
  have hηV : η ∈ V := hηO _ V.isOpen ⟨x, hxV, hx⟩
  refine ncard_add_le_of_topologicalKrullDim hV c hηV hVY S
    (fun i hi => (hiff η hηV).1 hηY i hi) fun O hO hηO' => hd.trans ?_
  refine (topologicalKrullDim_le_inter_of_isOpen X.hom isClosed_closure hcl
    (hO.inter hY.isOpen_coborder)
    ⟨η, subset_closure hηY, hηO', subset_coborder hηY⟩).trans' ?_ |>.trans ?_
  · exact (IsEmbedding.inclusion subset_closure).isInducing.topologicalKrullDim_le
  · exact (IsEmbedding.inclusion (show closure Y ∩ (O ∩ coborder Y) ⊆ O ∩ Y from
      fun y hy => ⟨hy.2.1, coborder_inter_closure.subset ⟨hy.2.2, hy.1⟩⟩)).isInducing
        |>.topologicalKrullDim_le

variable [IsAlgClosed k] [IsProper X.hom] {C S : Set X.left} (hC : IsClosed C)
  (hMC : IsZeroOn M ⟨Cᶜ, hC.isOpen_compl⟩) (hS : IsLocallyClosed S)

omit [CharZero k] [Smooth X.hom] [IsAlgClosed k] [IsProper X.hom] in
include hMC in
/-- Extensions by any module with supports in `S` are covered by those with supports in `S ∩ C`. -/
theorem exists_surjective_ext_inter (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (q : ℕ) :
    ∃ g : Ext.{u} ((extendByZero (hS.inter hC.isLocallyClosed)).obj M) N q →ₗ[k]
        Ext.{u} ((extendByZero hS).obj M) N q, Function.Surjective g := by
  have hY' : IsLocallyClosed (Cᶜ ∩ S) := hC.isOpen_compl.isLocallyClosed.inter hS
  have hR : IsLocallyClosed (S \ Cᶜ) := hS.inter hC.isOpen_compl.isClosed_compl.isLocallyClosed
  obtain ⟨f, g, -, -, hex⟩ := exists_exact_extPrecomp (k := k) hS hC.isOpen_compl hY' hR M N q
  have := vanishBelow_of_isZeroOn (N := N) (b := q + 1) hMC Set.inter_subset_left hY' q
    (Nat.lt_succ_self q)
  revert hex g hR
  rw [Set.sdiff_compl]
  exact fun hR g hex => ⟨LanglandsStatement.extPrecomp (k := k) g N q, fun α => (hex α).1 (Subsingleton.elim _ _)⟩

omit [IsAlgClosed k] in
include hMC in
/-- Compactly supported cohomology on a subset away from the support vanishes. -/
theorem subsingleton_compactDeRham_of_disjoint (h : S ∩ C = ∅) (j : ℤ) :
    Subsingleton ((compactDeRham X hS j).obj M) :=
  subsingleton_compactDeRham_of_ext hS j fun n q _ => by
    refine vanishBelow_of_inter_of_isZeroOn (b := q + 1) hC hMC ?_ _ q (Nat.lt_succ_self q)
    rw [Set.inter_assoc, h, Set.inter_empty]
    exact vanishBelow_empty.{u}

include hMC in
/-- **The bound in the critical degree.** -/
theorem exists_finrank_compactDeRham_le_card (hM : IsCoherentDModule M)
    (hYC : Y ⊆ C) (hCY : IsClosed (C \ Y)) {n₀ dY e : ℕ} (hn₀ : C ⊆ dimensionLocus X n₀)
    (hchart : ∀ x ∈ Y, ∃ (U : X.left.Opens) (s : ℕ), x ∈ U ∧ s + dY ≤ n₀ ∧
      HasDeltaChart M Y n₀ s U)
    (hdim : topologicalKrullDim ↥(S ∩ Y) ≤ (e : WithBot ℕ∞)) {j : ℤ}
    (he : 2 * (e : ℤ) = j + dY)
    (hrest : ∀ q : ℕ, (q : ℤ) = n₀ - j →
      VanishBelow.{u} M (structureModule X) (q + 1) (S ∩ (C \ Y))) :
    ∃ t : Finset X.left,
      (∀ η ∈ t, η ∈ S ∩ C ∧ (e : WithBot ℕ∞) ≤ topologicalKrullDim ↥(S ∩ C ∩ closure {η})) ∧
      Module.Finite k ((compactDeRham X hS j).obj M) ∧
        Module.finrank k ((compactDeRham X hS j).obj M) ≤ t.card := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := { }
  have hother : ∀ n p : ℕ, n ≠ n₀ →
      Subsingleton (Ext.{u} ((extendByZero hS).obj M) (structureModuleOfDim X n) p) :=
    fun n p hn => by
      have := vanishBelow_of_inter_of_isZeroOn (N := structureModule X) (b := p + 1) hC hMC
        (Z := (dimensionLocus X n : Set X.left) ∩ S) (by
          rw [show (dimensionLocus X n : Set X.left) ∩ S ∩ C = ∅ from
            Set.eq_empty_of_forall_notMem fun y hy =>
              hn (dimensionLocus_unique hy.1.1 (hn₀ hy.2))]
          exact vanishBelow_empty.{u})
        ((dimensionLocus X n).isOpen.isLocallyClosed.inter hS) p (Nat.lt_succ_self p)
      exact subsingleton_ext_structureModuleOfDim hS
  by_cases hneg : (n₀ : ℤ) - j < 0
  · have : Subsingleton ((compactDeRham X hS j).obj M) :=
      subsingleton_compactDeRham_of_ext hS j fun n q hq => by
        have hn : n ≠ n₀ := by omega
        refine vanishBelow_of_inter_of_isZeroOn (b := q + 1) hC hMC ?_ _ q (Nat.lt_succ_self q)
        rw [show (dimensionLocus X n : Set X.left) ∩ S ∩ C = ∅ from
          Set.eq_empty_of_forall_notMem fun y hy =>
            hn (dimensionLocus_unique hy.1.1 (hn₀ hy.2))]
        exact vanishBelow_empty.{u}
    exact ⟨∅, by simp, inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = n₀ - j := ⟨_, Int.toNat_of_nonneg (not_lt.1 hneg)⟩
  have hSC := hS.inter hC.isLocallyClosed
  have hO : IsOpen (C \ Y)ᶜ := hCY.isOpen_compl
  have hSY : (C \ Y)ᶜ ∩ (S ∩ C) = S ∩ Y :=
    Set.ext fun y => ⟨fun h => ⟨h.2.1, by_contra fun hy => h.1 ⟨h.2.2, hy⟩⟩,
      fun h => ⟨fun h' => h'.2 h.2, h.1, hYC h.2⟩⟩
  have hTop : IsLocallyClosed ((C \ Y)ᶜ ∩ (S ∩ C)) := hO.isLocallyClosed.inter hSC
  have hRest : IsLocallyClosed ((S ∩ C) \ (C \ Y)ᶜ) :=
    hSC.inter hO.isClosed_compl.isLocallyClosed
  obtain ⟨t, ht, hfin, hle⟩ : ∃ t : Finset X.left,
      (∀ η ∈ t, η ∈ (C \ Y)ᶜ ∩ (S ∩ C) ∧
        (e : WithBot ℕ∞) ≤ topologicalKrullDim ↥((C \ Y)ᶜ ∩ (S ∩ C) ∩ closure {η})) ∧
      Module.Finite k (Ext.{u} ((extendByZero hTop).obj M) (structureModule X) q) ∧
      Module.finrank k (Ext.{u} ((extendByZero hTop).obj M) (structureModule X) q) ≤ t.card := by
    rcases ((C \ Y)ᶜ ∩ (S ∩ C)).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have : Subsingleton (Ext.{u} ((extendByZero hTop).obj M) (structureModule X) q) :=
        subsingleton_of_forall_eq 0 fun α => by
          rw [← Ext.mk₀_id_comp α, (isZero_extendByZero_of_empty hTop h M).eq_of_src (𝟙 _) 0,
            Ext.mk₀_zero, Ext.zero_comp]
      exact ⟨∅, by simp, inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
    obtain ⟨U, s, -, hs, -⟩ := hchart x (hSY.subset hx).2
    refine exists_finrank_ext_le_card_of_delta_cover hM hTop (n := n₀) (s := n₀ - dY) (d := e)
      (fun x hx => ?_) (hSY.symm ▸ hdim) (by omega)
    obtain ⟨U, s, hxU, hs, hU, c, T, hT, hTd, hE⟩ := hchart x (hSY.subset hx).2
    exact ⟨U, s, hxU, by omega, hU, c, T, hT,
      fun i hi => (hTd i hi).mono_left (hSY.subset.trans Set.inter_subset_right), hE⟩
  obtain ⟨F, G, -, -, hex⟩ :=
    exists_exact_extPrecomp (k := k) hSC hO hTop hRest M (structureModule X) q
  have hRC : (S ∩ C) \ (C \ Y)ᶜ = S ∩ (C \ Y) :=
    Set.ext fun y => ⟨fun h => ⟨h.1.1, not_not.1 h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h' h.2⟩⟩
  have := (hRC.symm ▸ hrest q hq : VanishBelow.{u} M (structureModule X) (q + 1) _) hRest q
    (Nat.lt_succ_self q)
  obtain ⟨hfin', hle'⟩ := Module.finite_and_finrank_le_of_exact hex
  rw [Module.finrank_zero_of_subsingleton (M :=
    Ext.{u} ((extendByZero hRest).obj M) (structureModule X) q), add_zero] at hle'
  obtain ⟨E⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (M := M) hSC
    (Set.inter_subset_right.trans hn₀) q
  obtain ⟨g, hg⟩ := exists_surjective_ext_inter hC hMC hS (structureModuleOfDim X n₀) q
  have : Module.Finite k
      (Ext.{u} ((extendByZero hSC).obj M) (structureModuleOfDim X n₀) q) :=
    Module.Finite.equiv E.symm
  have : Module.Finite k (Ext.{u} ((extendByZero hS).obj M) (structureModuleOfDim X n₀) q) :=
    Module.Finite.of_surjective g hg
  obtain ⟨hF, hb⟩ := finite_and_finrank_compactDeRham_le X hS hq fun n p hn _ => hother n p hn
  refine ⟨t, fun η hη => ⟨(ht η hη).1.2, (ht η hη).2.trans ?_⟩, hF,
    hb.trans ((g.finrank_le_finrank_of_surjective hg).trans
      (E.finrank_eq.trans_le (hle'.trans hle)))⟩
  exact (IsEmbedding.inclusion (show (C \ Y)ᶜ ∩ (S ∩ C) ∩ closure {η} ⊆ S ∩ C ∩ closure {η} from
    fun y hy => ⟨hy.1.2, hy.2⟩)).isInducing.topologicalKrullDim_le

end Semipurity
