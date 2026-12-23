import Canon.FurtherTheory.ConnectedPart
import Canon.Jacobi.TreeSpace
import Canon.Lemmas.Checks.StringLinkMeridians
import Canon.Lemmas.Jacobi.TreeBracketEquiv
import Canon.Lemmas.Kontsevich.Bracketed.MilnorInvariants

/-!
# The first trees of the integral of a string link

The first trees of the Kontsevich integral of a string link, from a Drinfeld associator, stand for
the value of the Milnor map. So the integral has no trees below a degree exactly when the Milnor
invariants up to a length vanish.

## Main results

* `FurtherNotions.BracketedIntegral.exists_linearEquiv_treeMap`: the trees of one degree are the kernel
  of a bracket map.
* `FurtherNotions.BracketedIntegral.mem_cyclePart_of_treeMap_eq_zero`: connected diagrams without trees.
* `FurtherNotions.BracketedIntegral.connectedPart_inf_cyclePart`: connected diagrams modulo cycles.
* `FurtherNotions.BracketedIntegral.mem_lowerCentralSeries_iff_isMilnorInvariant`: a longitude lies in
  a term of the lower central series exactly when its Milnor invariants up to a length vanish.
* `FurtherNotions.BracketedIntegral.forall_component_diagramIntegral_mem_cyclePart_iff`: so does the
  integral below a degree, modulo diagrams with a cycle.
-/

open FiniteTypeFoundations GradedCompletion Jacobi Jacobi.TangleSpace Kontsevich StrandChord
open FreeAlgebra (gradedPart)
open scoped TensorProduct

namespace FurtherNotions.BracketedIntegral

/-- **Trees and tensors.** The map `T ↦ ∑_v a_{c(v)} ⊗ T_v` is an isomorphism from the space of the
trees with `n` trivalent vertices onto `D_{n+1}(H)`, for all `n`, the chords included. -/
theorem exists_linearEquiv_treeMap (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    ∃ η : treeSpace K m n ≃ₗ[K] FreeLieAlgebra.bracketKernelB K (Fin m) (n + 1),
      ∀ x, (η x).1 = treeMap K m x.1 := by
  have h := bijOn_smul_treeMap (k := K) (m := m) one_ne_zero n
  simp only [one_smul] at h
  refine ⟨LinearEquiv.ofBijective
    (((treeMap K m).comp (treeSpace K m n).subtype).codRestrict _ fun x => h.mapsTo x.2)
    ⟨fun x y e => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val e)), fun y => ?_⟩,
    fun x => rfl⟩
  obtain ⟨x, hx, e⟩ := h.surjOn y.2
  exact ⟨⟨x, hx⟩, Subtype.ext e⟩

/-- The tree map takes combinations of diagrams of degree `n` into `D_n(H)`. -/
theorem treeMap_mem_bracketKernelB_of_mem_degreePart {K : Type*} [CommRing K] {m n : ℕ}
    {x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)} (hx : x ∈ degreePart K _ n) :
    treeMap K m x ∈ FreeLieAlgebra.bracketKernelB K (Fin m) n := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨D, rfl, rfl⟩ := h
    by_cases hD : D.IsTree
    · rw [treeMap_of_isTree K m hD]
      exact TangleDiagram.treeTensor_mem_bracketKernel_degree K hD
    · rw [treeMap_of_not_isTree K m hD]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

omit [CharZero K] in
/-- Combinations of connected diagrams with a cycle are combinations of diagrams with a cycle. -/
theorem span_connected_hasCycle_le_cyclePart : Submodule.span K {y | ∃ D : TangleDiagram (Fin m),
    (D.graph.Connected ∧ D.graph.HasCycle) ∧ y = of K (fun _ => SiteKind.asterisk) D} ≤
      cyclePart K _ :=
  Submodule.span_le.2 fun _ ⟨D, hD, e⟩ => Submodule.subset_span ⟨D, hD.2, e⟩

/-- A combination of connected diagrams on which the tree map vanishes is one of connected diagrams
with a cycle. -/
theorem mem_span_connected_hasCycle_of_treeMap_eq_zero
    {x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ FurtherTheory.connectedPart K _) (h : treeMap K m x = 0) :
    x ∈ Submodule.span K {y | ∃ D : TangleDiagram (Fin m),
      (D.graph.Connected ∧ D.graph.HasCycle) ∧ y = of K _ D} := by
  have hle : FurtherTheory.connectedPart K _ ≤ Submodule.span K {x | ∃ D : TangleDiagram (Fin m),
      D.IsTree ∧ x = of K (fun _ => SiteKind.asterisk) D} ⊔ Submodule.span K
        {y | ∃ D : TangleDiagram (Fin m),
          (D.graph.Connected ∧ D.graph.HasCycle) ∧ y = of K _ D} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    by_cases hc : D.graph.HasCycle
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨D, ⟨hD, hc⟩, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨D, ⟨hD, hc⟩, rfl⟩)
  obtain ⟨t, ht, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle hx)
  rw [treeMap_eq_of_sub_mem_cyclePart K m (y := t)
    (by simpa using span_connected_hasCycle_le_cyclePart hz)] at h
  rwa [Forest.eq_zero_of_treeMap_eq_zero ht h, zero_add]

/-- A combination of connected diagrams on which the tree map vanishes is one of diagrams with a
cycle. -/
theorem mem_cyclePart_of_treeMap_eq_zero {x : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ FurtherTheory.connectedPart K _) (h : treeMap K m x = 0) : x ∈ cyclePart K _ :=
  span_connected_hasCycle_le_cyclePart (mem_span_connected_hasCycle_of_treeMap_eq_zero hx h)

variable (K m) in
/-- **Connected diagrams modulo cycles.** The combinations of connected diagrams with coloured legs
that are also combinations of diagrams with a cycle are those of connected diagrams with a cycle. So
the space of connected diagrams modulo the connected diagrams with a cycle is contained in the space
of all diagrams modulo the diagrams with a cycle. -/
theorem connectedPart_inf_cyclePart :
    FurtherTheory.connectedPart K (fun _ : Fin m => SiteKind.asterisk) ⊓ cyclePart K _ =
      Submodule.span K {y | ∃ D : TangleDiagram (Fin m),
        (D.graph.Connected ∧ D.graph.HasCycle) ∧ y = of K _ D} :=
  le_antisymm (fun _ h => mem_span_connected_hasCycle_of_treeMap_eq_zero h.1
      (cyclePart_le_ker_treeMap K m h.2))
    (le_inf (Submodule.span_le.2 fun _ ⟨D, hD, e⟩ => Submodule.subset_span ⟨D, hD.1, e⟩)
      span_connected_hasCycle_le_cyclePart)

/-- The Magnus expansion of an element of a free group is `1` up to the degree `k` exactly when its
integer coefficients on the non-empty words of length at most `k` vanish. -/
theorem magnus_sub_one_mem_degreeGE_iff {R : Type*} [CommRing R] [CharZero R] {X : Type*} {k : ℕ}
    {g : FreeGroup X} :
    (FreeGroup.magnus R X g : GradedCompletion (gradedPart R X)) - 1 ∈
        degreeGE (gradedPart R X) (k + 1) ↔
      ∀ I : List X, I ≠ [] → I.length ≤ k →
        FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ X g :
          GradedCompletion (gradedPart ℤ X)) = 0 := by
  classical
  have h := magnus_sub_mem_degreeGE_iff (R := R) (k := k) (g := g) (g' := 1)
  rw [map_one, map_one, Units.val_one, Units.val_one] at h
  exact h.trans <| forall₃_congr fun I hI _ => by
    rw [FreeAlgebra.wordCoeffL_one, if_neg (show FreeMonoid.ofList I ≠ 1 from hI)]

/-- An element of a free group lies in the term of index `k` of the lower central series exactly
when its Magnus expansion is `1` up to the degree `k`. -/
theorem mem_lowerCentralSeries_iff_magnus {X : Type*} {k : ℕ} {g : FreeGroup X} :
    g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k ↔
      (FreeGroup.magnus K X g : GradedCompletion (gradedPart K X)) - 1 ∈
        degreeGE (gradedPart K X) (k + 1) :=
  ⟨fun h => (FreeGroup.exists_leadsIn_of_mem_lowerCentralSeries k h).choose_spec.1, fun h =>
    Checks.StringLinkMeridians.mem_lowerCentralSeries_of_magnus <|
      magnus_sub_one_mem_degreeGE_iff.2 (magnus_sub_one_mem_degreeGE_iff.1 h)⟩

variable {p : Fin m → ℝ} {T : TangleB m 0}

/-- **Longitudes and the lower central series.** A word for the longitude of a string lies in the
term of index `n` of the lower central series of the free group exactly when the Milnor invariants
of this string of length at most `n + 1` vanish. -/
theorem mem_lowerCentralSeries_iff_isMilnorInvariant {hT : T.IsStringLink p} {j : Fin m} {k n : ℕ}
    (hn : n ≤ k) {w : FreeGroup (Fin m)} (hw : hT.IsZeroFramedLongitudeWord k j w) :
    w ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries n ↔
      ∀ I : List (Fin m), I ≠ [] → I.length ≤ n → hT.IsMilnorInvariant I j 0 := by
  rw [mem_lowerCentralSeries_iff_magnus (K := ℚ), magnus_sub_one_mem_degreeGE_iff]
  refine forall₃_congr fun I hI hIn => ?_
  have h := hw.isMilnorInvariant_wordCoeff hI (hIn.trans hn)
  exact ⟨fun e => e ▸ h, h.eq⟩

/-- Elements of a term of the lower central series on which the Milnor map vanishes lie in the next
term. -/
theorem mem_lowerCentralSeries_of_milnorMap_eq_zero {k : ℕ} {w : Fin m → FreeGroup (Fin m)}
    (hw : ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k)
    (h : FreeGroup.milnorMap K (k + 1) w = 0) (j : Fin m) :
    w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k + 1) := by
  have hj : FreeGroup.lieClass K (k + 1) (w j) = 0 := by
    have h1 := congrArg (TensorProduct.lid K (FreeLieAlgebra K (Fin m)) ∘
      (Finsupp.lapply j).rTensor _) h
    simpa [FreeGroup.milnorMap, Finsupp.single_apply] using h1
  obtain ⟨h1, -, h2⟩ := FreeGroup.leadsIn_lieClass (K := K) k (hw j)
  rw [hj, map_zero] at h2
  refine (mem_lowerCentralSeries_iff_magnus (K := K)).2 (mem_degreeGE.2 fun d hd => ?_)
  rcases (Nat.lt_succ_iff.1 hd).eq_or_lt with rfl | hd
  · exact h2.symm
  · exact mem_degreeGE.1 h1 d hd

variable {φ : GradedCompletion (gradedPart K (Fin 2))} {D : QTangleDecomposition (Fin m)}
  {b : NonAssocWord Unit}

/-- **The first trees and the Milnor invariants.** The integral of a string link with the framing
numbers zero is a combination of diagrams with a cycle in every degree from `1` to `k - 1` exactly
when the Milnor invariants of length at most `k` vanish. -/
theorem forall_component_diagramIntegral_mem_cyclePart_iff
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (hT : T.IsStringLink p)
    (hD : IsStringLinkDiagram b T 0 D) {k : ℕ} :
    (∀ d, 1 ≤ d → d < k →
        component _ d (diagramIntegral (associatorOfSeries K φ) D) ∈ cyclePart K _) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
        hT.IsMilnorInvariant I j 0 := by
  rcases k with _ | k
  · simp
  choose w hw using fun j => hT.exists_isZeroFramedLongitudeWord (k + 1) j
  simp only [Nat.add_le_add_iff_right]
  rw [forall_comm, ← forall_congr' fun j =>
    mem_lowerCentralSeries_iff_isMilnorInvariant k.le_succ (hw j)]
  refine ⟨fun h => ?_, fun h => (treeMap_component_diagramIntegral hφ hT hD k.succ_pos hw h).1⟩
  suffices hn : ∀ n ≤ k, ∀ j, w j ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries n from
    hn k le_rfl
  intro n
  induction n with
  | zero => exact fun _ _ => Subgroup.mem_top _
  | succ n ih =>
    intro hn
    refine mem_lowerCentralSeries_of_milnorMap_eq_zero (K := K) (ih (by omega)) ?_
    rw [← (treeMap_component_diagramIntegral hφ hT hD n.succ_pos
      (fun j => (hw j).mono (by omega)) (ih (by omega))).2]
    exact cyclePart_le_ker_treeMap K m
      (strandSymm_symm_mem_cyclePart_iff.2 (h _ n.succ_pos (by omega)))

end FurtherNotions.BracketedIntegral
