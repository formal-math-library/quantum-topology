import Canon.FurtherTheory.RelativeTensor
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.InfinityCat.BarExistence.VaryingEntries
import Canon.Lemmas.InfinityCat.BarRealization.BarConstruction
import Canon.Lemmas.InfinityCat.MonoidalTensorExists

/-!
# Transport in the bar construction preserves colimits in each variable

A family over `[n]` in the two-sided bar construction has `n + 2` entries, one in `M`, `n` in `A`
and one in `N`. If one of them preserves colimits and the others are constant, then the same holds
for the transported family over `[m]`, for each map `[m] ⟶ [n]`.

## Main results

* `InfinityCat.BarExistence.preservesColimitsInEachEntry_transport`: functors that preserve colimits
  in each variable still do so after transport.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FoundationalLemmas.MonoidalTensor FurtherTheory.StableRelativeTensor

namespace InfinityCat.BarExistence

open BarRealization

/-- The entry of a varying family that a monotone map gives. -/
theorem exists_entry {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (e : ℕ) :
    ∃ e' ≤ m + 1, ∀ k : Fin (m + 1), (α k : ℕ) < e ↔ (k : ℕ) < e' := by
  by_cases h : ∀ k, (α k : ℕ) < e
  · exact ⟨m + 1, le_rfl, fun k => ⟨fun _ => k.2, fun _ => h k⟩⟩
  · push Not at h
    obtain ⟨k, hk, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin (m + 1)))
      {k | e ≤ (α k : ℕ)} h
    refine ⟨k, k.2.le, fun k' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · by_contra hk'
      have : (α k : ℕ) ≤ α k' := α.monotone (Fin.le_def.2 (not_lt.1 hk'))
      have : e ≤ (α k : ℕ) := hk
      omega
    · by_contra hk'
      exact hmin k' (show e ≤ (α k' : ℕ) from not_lt.1 hk') h'

variable {K X Y Z : SSet.{u}}

/-- A family varies in one entry only, written with the number of the entry. -/
theorem exists_variesWhen_iff {n : ℕ} {x : K ⟶ X} {y : Fin n → (K ⟶ Y)} {z : K ⟶ Z} :
    (SSet.PreservesSmallColimits.{w} x ∧ (∀ i, IsEssentiallyConstant (y i)) ∧
        IsEssentiallyConstant z ∨
      IsEssentiallyConstant x ∧ ((∃ i, SSet.PreservesSmallColimits.{w} (y i) ∧
          (∀ k, k ≠ i → IsEssentiallyConstant (y k)) ∧ IsEssentiallyConstant z) ∨
        (∀ i, IsEssentiallyConstant (y i)) ∧ SSet.PreservesSmallColimits.{w} z)) ↔
    ∃ e ≤ n + 1, VariesWhen.{w} (e = 0) x ∧ (∀ i : Fin n, VariesWhen.{w} (e = i + 1) (y i)) ∧
      VariesWhen.{w} (e = n + 1) z := by
  constructor
  · rintro (⟨hx, hy, hz⟩ | ⟨hx, ⟨i, hi, hy, hz⟩ | ⟨hy, hz⟩⟩)
    · exact ⟨0, by omega, ⟨fun _ => hx, fun h => absurd rfl h⟩,
        fun i => ⟨fun h => by omega, fun _ => hy i⟩, fun h => by omega, fun _ => hz⟩
    · refine ⟨i + 1, by omega, ⟨fun h => by omega, fun _ => hx⟩,
        fun k => ⟨fun h => ?_, fun h => ?_⟩, fun h => by omega, fun _ => hz⟩
      · obtain rfl : i = k := Fin.ext (by omega)
        exact hi
      · exact hy k fun hk => h (by rw [hk])
    · exact ⟨n + 1, le_rfl, ⟨fun h => by omega, fun _ => hx⟩,
        fun i => ⟨fun h => by omega, fun _ => hy i⟩, fun _ => hz, fun h => absurd rfl h⟩
  · rintro ⟨e, he, hx, hy, hz⟩
    obtain rfl | h := Nat.eq_zero_or_pos e
    · exact Or.inl ⟨hx.1 rfl, fun i => (hy i).2 (by omega), hz.2 (by omega)⟩
    · refine Or.inr ⟨hx.2 (by omega), ?_⟩
      obtain rfl | h' := he.eq_or_lt
      · exact Or.inr ⟨fun i => (hy i).2 (by omega), hz.1 rfl⟩
      · refine Or.inl ⟨⟨e - 1, by omega⟩, (hy _).1 (by simp; omega),
          fun k hk => (hy k).2 fun h => ?_, hz.2 (by omega)⟩
        exact hk (Fin.ext (by simp; omega))

/-- A square of functors followed by a functor. -/
theorem areNaturallyEquivalent_of_square {A B C D E : SSet.{u}} [Quasicategory E] {a : A ⟶ B}
    {b : B ⟶ D} {a' : A ⟶ C} {b' : C ⟶ D} {y : D ⟶ E} {v : B ⟶ E}
    (h : AreNaturallyEquivalent (a ≫ b) (a' ≫ b')) (h' : AreNaturallyEquivalent (b ≫ y) v) :
    AreNaturallyEquivalent (a' ≫ b' ≫ y) (a ≫ v) := by
  have e := h.comp_right y
  rw [Category.assoc, Category.assoc] at e
  exact e.symm.trans (h'.comp_left a)

/-- An entry of a transported family. -/
theorem areNaturallyEquivalent_transport_entry {x : X ⟶ NDelta.{u} 1} {q : Y ⟶ NDelta.{u} 1}
    (hq : IsCoCartesianFibration q) (f : X ⟶ Y) (hf : f ≫ q = x)
    (hfc : ∀ e, IsCoCartesianEdge x e → IsCoCartesianEdge q (f.app _ e)) {a b c : SimplexCategory}
    {α : b ⟶ a} {t : (fibre x (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre x (NDelta.pt fun _ => b)}
    (ht : IsAssociatedFunctor x (NDelta.edgeOf α) t) {ψ : c ⟶ b}
    {y : (fibre q (NDelta.pt fun _ => b) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => c)}
    (hy : IsAssociatedFunctor q (NDelta.edgeOf ψ) y) {χ : c ⟶ a} (hχ : ψ ≫ α = χ)
    {v : (fibre q (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => c)}
    (hv : IsAssociatedFunctor q (NDelta.edgeOf χ) v) :
    AreNaturallyEquivalent (t ≫ fibreMap f hf _ ≫ y) (fibreMap f hf _ ≫ v) := by
  have := hq.1
  have := quasicategory_fibre q (NDelta.pt fun _ : Fin 1 => c)
  obtain ⟨t', ht'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NDelta.edgeOf.{u} α)
  exact areNaturallyEquivalent_of_square
    (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hq f hf hfc ht ht')
    (areNaturallyEquivalent_edgeOf_comp hq ht' hy hχ hv)

variable {A M N : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Transport in the bar construction preserves colimits in each variable.** -/
theorem preservesColimitsInEachEntry_transport
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l) {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    {t : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋n⦌) : SSet.{w + 1}) ⟶
      fibre (barToBase p r l) (NDelta.pt fun _ => ⦋m⦌)}
    (ht : IsAssociatedFunctor (barToBase p r l) (NDelta.edgeOf α) t) {E : SSet.{w + 1}}
    {G : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋m⦌) : SSet.{w + 1}) ⟶ E}
    (hG : PreservesColimitsInEachEntry.{w} p r l m G) :
    PreservesColimitsInEachEntry.{w} p r l n (t ≫ G) := by
  intro K j R c L hR hc hL hj
  have hp := hl.tensored.isDeltaMonoidal
  have hpc := hp.isCoCartesianFibration
  have hrp := FurtherTheory.RightTensored.isCoCartesianFibration hr.tensored
  have hlp := hl.tensored.isCoCartesianFibration
  have hrc := FurtherTheory.RightTensored.isCoCartesianEdge_map hr.tensored
  have hlc := hl.tensored.isCoCartesianEdge_map
  obtain ⟨hbar, hproj⟩ := isCoCartesianFibration_and_components hpc hrp hlp hrc hlc
    hl.tensored.isIsofibration
  have := hpc.1
  have := hrp.1
  have := hlp.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}) := quasicategory_fibre p _
  have : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}) := quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{w + 1}) := quasicategory_fibre (l ≫ p) _
  obtain ⟨TA, hTA⟩ := hp.exists_isMonoidalProduct
  obtain ⟨TN, hTN⟩ := FurtherTheory.exists_isActionFunctor_of_isLeftTensored hl.tensored
  obtain ⟨F, D, TM, hF, hD, hTM, hTMc⟩ := FurtherTheory.RightTensored.exists_action.{w} hr.tensored
  obtain ⟨e, he, hx, hy, hz⟩ := exists_variesWhen_iff.1 hj
  obtain ⟨e', he', h⟩ := exists_entry (m := m) (n := n) (SimplexCategory.Hom.toOrderHom α) e
  obtain ⟨R', hR'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hrp
    (vertexEdge.{w + 1} m 0)
  obtain ⟨L', hL'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hlp
    (vertexEdge.{w + 1} m (Fin.last m))
  choose c' hc' using fun i : Fin m =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hpc (cellEdgeAt.{w + 1} m i)
  refine (congrArg SSet.PreservesSmallColimits.{w} (Category.assoc j t G)).mp
    (hG K (j ≫ t) R' c' L' hR' hc' hL' (exists_variesWhen_iff.2 ⟨e', he', ?_, fun i => ?_, ?_⟩))
  · obtain ⟨V, hV⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hrp
      (vertexEdge.{w + 1} n (SimplexCategory.Hom.toOrderHom α 0))
    have h₁ := variesWhen_rightVertex hpc hrp hrc hF hD hTM (hTMc hr.action) (j ≫ rightPart p r l n)
      hc hy hR hx _ hV
    refine h₁.comp_congr (areNaturallyEquivalent_transport_entry hrp (pullback.fst r l) rfl
      (fun e he => (hproj e he).1) ht hR' (by ext x : 3; rfl) hV) ?_
    have := h 0
    rw [Fin.val_zero] at this
    omega
  · have hi := α.toOrderHom.monotone i.castSucc_le_succ
    obtain ⟨V, hV⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpc
      (NDelta.edgeOf.{w + 1} (SimplexCategory.mkOfLe _ _ hi))
    have h₁ := variesWhen_interval hTA (hl.product _ hTA) (j ≫ middlePart p r l n) hc hy _ _ hi hV
    refine h₁.comp_congr (areNaturallyEquivalent_transport_entry hpc (pullback.fst r l ≫ r)
      (Category.assoc _ _ _) (fun e he => hrc _ (hproj e he).1) ht (ψ := SimplexCategory.mkOfSucc i)
      (hc' i) (by ext x : 3; fin_cases x <;> rfl) hV) ?_
    have h₃ := h i.castSucc
    have h₄ := h i.succ
    rw [Fin.val_castSucc] at h₃
    rw [Fin.val_succ] at h₄
    omega
  · obtain ⟨V, hV⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hlp
      (vertexEdge.{w + 1} n (SimplexCategory.Hom.toOrderHom α (Fin.last m)))
    have h₁ := variesWhen_leftVertex hpc hlp hlc hTN (hl.action _ hTN) (j ≫ leftPart p r l n) he
      hc (fun i => ?_) hL hz _ hV
    · refine h₁.comp_congr (areNaturallyEquivalent_transport_entry hlp (pullback.snd r l)
        (snd_comp_eq_barToBase p r l) (fun e he => (hproj e he).2) ht hL' (by ext x : 3; rfl) hV) ?_
      have := h (Fin.last m)
      rw [Fin.val_last] at this
      omega
    · refine (congrArg (VariesWhen.{w} _) ?_).mp (hy i)
      rw [← leftPart_scalarsMap]
      exact (congrArg (j ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

end InfinityCat.BarExistence
