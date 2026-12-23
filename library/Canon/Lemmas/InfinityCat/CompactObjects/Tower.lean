import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial

/-!
# Towers of eventually trivial maps

A countable tower of eventually trivial maps over a `κ`-filtered base, `κ` uncountable, has an
eventually trivial composite: one solves stage by stage along a chain of edges of the base, and
then pushes all the solutions compatibly to a vertex under the chain.

## Main results

* `SSet.EventuallyTrivial.of_tower`: the composite of the tower.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet.EventuallyTrivial

/-- The limit of a tower of eventually trivial maps over a `κ`-filtered base is eventually
trivial over the bottom of the tower, for `κ` uncountable. -/
theorem of_tower {K L : SSet.{u}} {κ : Cardinal.{w}} (hK : IsCardinalFiltered κ K)
    (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ) {E : ℕ → SSet.{u}} (f : ∀ m, E (m + 1) ⟶ E m)
    (π : ∀ m, E m ⟶ K) (hfπ : ∀ m, f m ≫ π m = π (m + 1)) (g : ∀ m, L ⟶ E m)
    (hgf : ∀ m, g (m + 1) ≫ f m = g m)
    (hex : ∀ {Z : SSet.{u}} (x : ∀ m, Z ⟶ E m), (∀ m, x (m + 1) ≫ f m = x m) →
      ∃ h : Z ⟶ L, ∀ m, h ≫ g m = x m)
    (hext : ∀ {Z : SSet.{u}} (h h' : Z ⟶ L), (∀ m, h ≫ g m = h' ≫ g m) → h = h')
    (hf : ∀ m, leftFibrations (f m)) (hg : ∀ m, leftFibrations (g m))
    (hπ : ∀ m, leftFibrations (π m)) (h : ∀ m, EventuallyTrivial (f m) (π m)) :
    EventuallyTrivial (g 0) (π 0) := by
  intro n k u v hu hv
  let i : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  -- the stages
  let S (m : ℕ) := { s : (K _⦋0⦌) × ((∂Δ[n] : SSet.{u}) ⟶ L) × (Δ[n] ⟶ E m) //
    s.2.1 ≫ g m = i ≫ s.2.2 ∧ s.2.2 ≫ π m = const s.1 }
  have step : ∀ (m : ℕ) (s : S m), ∃ (s' : S (m + 1)) (e : Edge s.1.1 s'.1.1)
      (H : Δ[n] ⊗ Δ[1] ⟶ E m) (U : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ L),
      H ≫ π m = snd _ _ ≫ e.toMap ∧ ι₀ ≫ H = s.1.2.2 ∧ U ≫ g m = (i ▷ _) ≫ H ∧
        ι₀ ≫ U = s.1.2.1 ∧ ι₁ ≫ U = s'.1.2.1 ∧ s'.1.2.2 ≫ f m = ι₁ ≫ H := by
    rintro m ⟨⟨k₀, u₀, w₀⟩, hs, hk⟩
    obtain ⟨k', e, H, U', hH, hH₀, hU', hU'₀, w', hw'i, hw'⟩ :=
      h m n k₀ (u₀ ≫ g (m + 1)) w₀ (by rw [Category.assoc, hgf, hs]) hk
    obtain ⟨U, hU, hU₀⟩ := (hg (m + 1)).exists_homotopy_lift₀ U' u₀ hU'₀.symm
    have hUf : U ≫ g m = (i ▷ _) ≫ H := by rw [← hgf, reassoc_of% hU, hU']
    refine ⟨⟨⟨k', ι₁ ≫ U, w'⟩, ?_, ?_⟩, e, H, U, hH, hH₀, hUf, hU₀, rfl, hw'⟩
    · rw [Category.assoc, hU, hw'i]
    · rw [← hfπ, reassoc_of% hw', hH, Edge.ι₁_snd_toMap]
  choose next e H U hH hH₀ hU hU₀ hU₁ hw using step
  let s : ∀ m, S m := fun m => Nat.rec ⟨⟨k, u, v⟩, hu, hv⟩ next m
  -- a vertex under the chain
  obtain ⟨z, l, hl⟩ := hK.exists_cocone_edges hκ (J := ULift.{u} ℕ) (ι := ULift.{u} ℕ)
    (by simpa [HasCardinalLT] using hκ₀)
    (by simpa [HasCardinalLT] using hκ₀) (fun m => (s m.down).1.1)
    (fun m => ⟨m.down⟩) (fun m => ⟨m.down + 1⟩) (fun m => e m.down (s m.down))
  -- the transports to it
  let P (m : ℕ) := { t : (Δ[n] ⊗ Δ[1] ⟶ E m) × ((∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ L) //
    t.1 ≫ π m = snd _ _ ≫ (l ⟨m⟩).toMap ∧ ι₀ ≫ t.1 = (s m).1.2.2 ∧
      t.2 ≫ g m = (i ▷ _) ≫ t.1 ∧ ι₀ ≫ t.2 = (s m).1.2.1 }
  have push : ∀ (m : ℕ) (t : P m), ∃ t' : P (m + 1), ι₁ ≫ t'.1.2 = ι₁ ≫ t.1.2 ∧
      ι₁ ≫ t'.1.1 ≫ f m = ι₁ ≫ t.1.1 := by
    rintro m ⟨⟨T, V⟩, hT, hT₀, hV, hV₀⟩
    dsimp only at hT hT₀ hV hV₀ ⊢
    have c := (hl ⟨m⟩).some
    obtain ⟨c₂, c₁, c₀⟩ := c.δ_comp_simplex
    have hgπ : leftFibrations (g m ≫ π m) := (hg m).comp (hπ m)
    obtain ⟨W, hW, hW₁, hW₂⟩ := hgπ.exists_triangle_lift₀
      (snd _ _ ≫ yonedaEquiv.symm c.simplex) (U m (s m)) V
      (by rw [reassoc_of% hU, hH, whiskerRight_snd_assoc, whiskerLeft_snd_assoc, c₂])
      (by rw [reassoc_of% hV, hT, whiskerRight_snd_assoc, whiskerLeft_snd_assoc, c₁])
      (by rw [hU₀, hV₀])
    have hnext : (s (m + 1)).1.2.1 ≫ g (m + 1) = i ≫ (s (m + 1)).1.2.2 := (s (m + 1)).2.1
    obtain ⟨T', hT'π, hT'₀, hT'i, hT'₁⟩ := exists_push (hf m) (hπ m) i c (W ≫ g (m + 1))
      (by rw [Category.assoc, reassoc_of% hgf, hW]) (H m (s m)) T (hH _ _) hT
      (by rw [hH₀, hT₀])
      (by rw [Category.assoc, hgf, reassoc_of% hW₁, hU])
      (by rw [Category.assoc, hgf, reassoc_of% hW₂, hV]) (s (m + 1)).1.2.2 (hw _ _)
      (by
        rw [← hnext, show (s (m + 1)).1.2.1 = ι₁ ≫ U m (s m) from (hU₁ m (s m)).symm, ← hW₁,
          Category.assoc, Category.assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
        rfl)
    refine ⟨⟨⟨T', ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.δ 0) ≫ W⟩, ?_, hT'₀, ?_, ?_⟩, ?_, ?_⟩
    · exact (congrArg (T' ≫ ·) (hfπ m)).symm.trans hT'π
    · rw [Category.assoc, hT'i]
    · rw [show (s (m + 1)).1.2.1 = ι₁ ≫ U m (s m) from (hU₁ m (s m)).symm, ← hW₁,
        ι₀_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
      rfl
    · dsimp only
      rw [← hW₂, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
      rfl
    · exact hT'₁
  choose push' hpushV hpushT using push
  obtain ⟨T₀, V₀, hT₀, hT₀₀, hV₀, hV₀₀⟩ := exists_transports (hg 0) (hπ 0) hu hv (l ⟨0⟩)
  let t : ∀ m, P m := fun m => Nat.rec ⟨⟨T₀, V₀⟩, hT₀, hT₀₀, hV₀, hV₀₀⟩ push' m
  have hV : ∀ m, ι₁ ≫ (t m).1.2 = ι₁ ≫ V₀ := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => exact (hpushV m (t m)).trans ih
  obtain ⟨x, hx⟩ := hex (fun m => ι₁ ≫ (t m).1.1)
    fun m => (Category.assoc _ _ _).trans (hpushT m (t m))
  refine ⟨z, l ⟨0⟩, T₀, V₀, hT₀, hT₀₀, hV₀, hV₀₀, x, hext _ _ fun m => ?_, hx 0⟩
  rw [Category.assoc, hx, ← hV m, Category.assoc, (t m).2.2.2.1, ι₁_comp_assoc]

end SSet.EventuallyTrivial
