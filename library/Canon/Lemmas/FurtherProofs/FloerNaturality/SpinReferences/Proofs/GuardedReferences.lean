/-
Wound families are references for guarded settings.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSettings

/-!
# References for guarded settings

A lower family that is wound often round finitely many families and an upper family that is wound
often round these and the lower one are references for all guarded settings of the given families.

## Main results

* `FurtherProofs.FloerNaturality.hasReferences_isGuardedSetting`: the references.
* `FurtherProofs.FloerNaturality.exists_isGuardedSetting`: guarded settings exist.
-/

open Set Function Filter HeegaardFloer FloerAnalysis Manifold3 FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k}
  {a₀ b₀ : CircleFamily E}

/-- Wound families are related to the given one. -/
theorem eventually_areEquivalentFamilies {F : CutFamily E.Surface (Fin E.d)} {β : CircleFamily E} :
    ∀ᶠ b in woundFamilies F (E.w m) β, AreEquivalentFamilies (E.w m) β b :=
  (eventually_isWound finite_empty (fun _ h => h.elim) finite_empty finite_empty (empty_disjoint _)
    0).mono fun _ hb => .single (.inl hb.isotopy)

/-- **Guarded settings have references**, the same for all pairings. -/
theorem hasReferences_exists_isGuardedSetting (hk : E.k = 1)
    {C : Set (C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ)} (hC : ∀ χ ∈ C, ∀ g, χ (realClass g) = 0)
    (ha₀ : MOV.IsSystem {E.w m} a₀) (hb₀ : MOV.IsSystem {E.w m} b₀) :
    HasReferences m (fun {_} f c T T' => ∃ χ ∈ C, IsGuardedSetting χ m a₀ b₀ f c T T') a₀ b₀ := by
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha₀.isSmoothEmbedding ha₀.disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hb₀.isSmoothEmbedding hb₀.disjoint
  have h1 := neBot_woundFamilies ha₀ hF
  have h2 := neBot_woundFamilies hb₀ hG
  -- one more upper family, for settings with two or three families
  have up : ∀ {χ} {N : ℕ} {f : Flavour} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)}
      {T₁ T₁' : Set (Fin (N + 1))}, χ ∈ C → IsGuardedSetting χ m a₀ b₀ f c T T' →
      Disjoint T₁ T₁' → (∀ a : Fin N, a.castSucc ∈ T₁ ↔ a ∈ T) →
      (∀ a : Fin N, a.castSucc ∈ T₁' ↔ a ∈ T') → Fin.last N ∉ T₁ →
      ∀ᶠ b in woundFamilies G (E.w m) b₀,
        IsGuardedSetting χ m a₀ b₀ f (Fin.snoc c b : Fin (N + 1) → CircleFamily E) T₁ T₁' :=
    fun hχ h hd hT hT' hl =>
      h.eventually_snoc hk (hC _ hχ) hb₀ G hd hT hT' (fun h => absurd h hl) fun _ => rfl
  have lo : ∀ {χ} {N : ℕ} {f : Flavour} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)}
      {T₁ : Set (Fin (N + 1))}, χ ∈ C → IsGuardedSetting χ m a₀ b₀ f c T T' →
      (∀ a : Fin N, a.castSucc ∈ T₁ ↔ a ∈ T) → ∀ᶠ a in woundFamilies F (E.w m) a₀,
        IsGuardedSetting χ m a₀ b₀ .minus (Fin.snoc c a : Fin (N + 1) → CircleFamily E) T₁ ∅ :=
    fun hχ h hT => (h.lower_only (hC _ hχ)).eventually_snoc hk (hC _ hχ) ha₀ F (disjoint_empty _) hT
      (by simp) (fun _ => rfl) fun h => absurd h (notMem_empty _)
  refine ⟨(woundFamilies F (E.w m) a₀).curry (woundFamilies G (E.w m) b₀), ?_, ?_,
    fun f a a' b b' _ _ => ⟨fun ⟨χ, hχ, h⟩ => ?_, fun ⟨χ, hχ, h⟩ => ?_, fun ⟨χ, hχ, h⟩ => ?_⟩⟩
  · rw [← frequently_true_iff_neBot, frequently_curry_iff]
    exact (frequently_const.2 <| frequently_const.2 trivial)
  · rw [eventually_curry_iff]
    exact eventually_areEquivalentFamilies.mono fun a ha =>
      eventually_areEquivalentFamilies.mono fun b hb => ⟨ha, hb⟩
  · rw [eventually_curry_iff]
    filter_upwards [lo (T₁ := {0, 2}) hχ h (by decide)] with p hp
    filter_upwards [up (T₁ := {0}) (T₁' := {1, 2}) hχ h (by simp) (by decide) (by decide)
      (by decide), up (T₁ := {0, 2}) (T₁' := {3}) hχ hp (by simp) (by decide) (by decide)
      (by decide)] with q hq hq'
    have e : (Fin.snoc ![a, b] q : Fin 3 → CircleFamily E) = ![a, b, q] := by
      funext i
      fin_cases i <;> rfl
    have e' : (Fin.snoc (Fin.snoc ![a, b] p : Fin 3 → CircleFamily E) q : Fin 4 → CircleFamily E) ∘
        ![2, 0, 3] = ![p, a, q] := by
      funext i
      fin_cases i <;> rfl
    exact ⟨⟨χ, hχ, e ▸ hq⟩, χ, hχ, e' ▸ hq'.comp (by decide) (by decide) (by decide) (by decide)⟩
  · rw [eventually_curry_iff]
    refine .of_forall fun p => ?_
    filter_upwards [up (T₁ := {0}) (T₁' := {1, 2, 3}) hχ h (by simp) (by decide) (by decide)
      (by decide)] with q hq
    have e : (Fin.snoc ![a, b, b'] q : Fin 4 → CircleFamily E) = ![a, b, b', q] := by
      funext i
      fin_cases i <;> rfl
    exact ⟨χ, hχ, e ▸ hq⟩
  · rw [eventually_curry_iff]
    filter_upwards [lo (T₁ := {0, 1, 3}) hχ h (by decide)] with p hp
    filter_upwards [up (T₁ := {0, 1}) (T₁' := {2, 3}) hχ h (by simp) (by decide) (by decide)
      (by decide), up (T₁ := {0, 1, 3}) (T₁' := {4}) hχ hp (by simp) (by decide) (by decide)
      (by decide)] with q hq hq'
    have e : (Fin.snoc ![a', a, b] q : Fin 4 → CircleFamily E) = ![a', a, b, q] := by
      funext i
      fin_cases i <;> rfl
    have e' : (Fin.snoc (Fin.snoc ![a', a, b] p : Fin 4 → CircleFamily E) q :
        Fin 5 → CircleFamily E) ∘ ![3, 0, 1, 4] = ![p, a', a, q] := by
      funext i
      fin_cases i <;> rfl
    exact ⟨⟨χ, hχ, e ▸ hq⟩, χ, hχ, e' ▸ hq'.comp (by decide) (by decide) (by decide) (by decide)⟩

/-- **Guarded settings have references.** -/
theorem hasReferences_isGuardedSetting (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
    (ha₀ : MOV.IsSystem {E.w m} a₀) (hb₀ : MOV.IsSystem {E.w m} b₀) :
    HasReferences m (fun {_} => IsGuardedSetting χ m a₀ b₀) a₀ b₀ := by
  have h := hasReferences_exists_isGuardedSetting hk (C := {χ}) (by simpa using hχ) ha₀ hb₀
  simpa only [mem_singleton_iff, exists_eq_left] using h

/-- **Guarded settings exist**: a lower and an upper family for the flavour with negative levels. -/
theorem exists_isGuardedSetting (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
    (ha₀ : MOV.IsSystem {E.w m} a₀) (hb₀ : MOV.IsSystem {E.w m} b₀) :
    ∃ a b, IsGuardedSetting χ m a₀ b₀ .minus ![a, b] {0} {1} := by
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha₀.isSmoothEmbedding ha₀.disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hb₀.isSmoothEmbedding hb₀.disjoint
  have h1 := neBot_woundFamilies ha₀ hF
  have h2 := neBot_woundFamilies hb₀ hG
  -- the circles of the diagram, on no side
  have h := areFamilies_pair (isDiagramFamily_lower E) (isDiagramFamily_upper E) E.crosses
  choose U hU using fun i => exists_cutFamily_of_circles (h.isDiagramFamily i).isSmoothEmbedding
    (h.isDiagramFamily i).disjoint
  have hg : IsGuardedSetting χ m a₀ b₀ .minus ![E.lower, E.upper] ∅ ∅ :=
    ⟨h, disjoint_empty _, fun _ h => h.elim, fun _ h => h.elim, U, fun a => iUnion_congr (hU a),
      fun q _ hq _ _ _ _ => funext fun a => hq a (by simp)⟩
  obtain ⟨a, ha⟩ := (hg.eventually_snoc hk hχ ha₀ F (T₁ := {2}) (T₁' := ∅) (disjoint_empty _)
    (by decide) (by simp) (fun _ => rfl) fun h => h.elim).exists
  obtain ⟨b, hb⟩ := (ha.eventually_snoc hk hχ hb₀ G (T₁ := {2}) (T₁' := {3}) (by simp) (by decide)
    (by decide) (fun h => absurd h (by decide)) fun _ => rfl).exists
  have e : (Fin.snoc (Fin.snoc ![E.lower, E.upper] a : Fin 3 → CircleFamily E) b :
      Fin 4 → CircleFamily E) ∘ ![2, 3] = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨a, b, e ▸ hb.comp (by decide) le_rfl (by decide) (by decide)⟩

end FurtherProofs.FloerNaturality
