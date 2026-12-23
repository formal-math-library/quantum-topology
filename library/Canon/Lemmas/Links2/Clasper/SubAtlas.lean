/-
Atlases of parts of the surface of a graph clasper.
-/
import Canon.Lemmas.Clasper.EdgeIncidence

/-!
# Atlases of parts of a graph clasper

Some constituents of a graph clasper and some of its edges have an atlas again if an edge belongs to
the selection exactly when the constituents at its ends do.

## Main result

* `Clasper.IsAtlas.comp_embedding`: the atlas of the selected constituents and edges.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The star charts of some constituents form an atlas, together with the edges between them, if
every edge at one of these constituents ends at these constituents only.  The ends of the edges are
at the same places as before. -/
theorem IsAtlas.comp_embedding (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {nl' nd' nn' ne' : ℕ} (i : Fin nl' ↪ Fin nl) (j : Fin nd' ↪ Fin nd) (k : Fin nn' ↪ Fin nn)
    (l : Fin ne' ↪ Fin ne)
    (hl : ∀ x, (ends x).1 ∈ range l ↔ endConstituent x ∈ range (Sum.map i (Sum.map j k))) :
    ∃ ends' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 ≃ Fin ne' × Bool,
      IsAtlas o γ (leaf ∘ i) (diskLeaf ∘ j) (node ∘ k) (edge ∘ l) ends' (twist ∘ l)
        (χ ∘ Sum.map i (Sum.map j k)) ∧
      ∀ x, Prod.map l id (ends' x) = ends (Sum.map i (Sum.map j (Prod.map k id)) x) := by
  -- the places of the selected constituents, and the ends of the selected edges
  let P : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
    Sum.map i (Sum.map j (Prod.map k id))
  let Q : Fin ne' × Bool → Fin ne × Bool := Prod.map l id
  have hP : Function.Injective P :=
    i.injective.sumMap (j.injective.sumMap (k.injective.prodMap Function.injective_id))
  have hQ : Function.Injective Q := l.injective.prodMap Function.injective_id
  have hc : ∀ x, endConstituent (P x) = Sum.map i (Sum.map j k) (endConstituent x) := by
    rintro (x | x | x) <;> rfl
  have hs : ∀ x, endSlot (P x) = endSlot x := by rintro (x | x | x) <;> rfl
  have hd : ∀ c : Fin nl' ⊕ Fin nd' ⊕ Fin nn',
      chartDomain (Sum.map i (Sum.map j k) c) = chartDomain c := by rintro (c | c | c) <;> rfl
  have hPr : ∀ x, x ∈ range P ↔ endConstituent x ∈ range (Sum.map i (Sum.map j k)) := by
    refine fun x => ⟨fun ⟨y, hy⟩ => ⟨_, (hc y).symm.trans (congrArg _ hy)⟩, ?_⟩
    rintro ⟨c, hx⟩
    rcases x with x | x | ⟨x, s⟩ <;> rcases c with c | c | c
    · exact ⟨Sum.inl c, congrArg Sum.inl (Sum.inl_injective hx)⟩
    · exact absurd hx (by simp [endConstituent])
    · exact absurd hx (by simp [endConstituent])
    · exact absurd hx (by simp [endConstituent])
    · exact ⟨Sum.inr (Sum.inl c), congrArg (Sum.inr ∘ Sum.inl)
        (Sum.inl_injective (Sum.inr_injective hx))⟩
    · exact absurd hx (by simp [endConstituent])
    · exact absurd hx (by simp [endConstituent])
    · exact absurd hx (by simp [endConstituent])
    · exact ⟨Sum.inr (Sum.inr (c, s)), congrArg (fun v => Sum.inr (Sum.inr (v, s)))
        (Sum.inr_injective (Sum.inr_injective hx))⟩
  have hQr : ∀ y, y ∈ range Q ↔ y.1 ∈ range l := by
    refine fun y => ⟨fun ⟨z, hz⟩ => ⟨z.1, congrArg Prod.fst hz⟩, fun ⟨e, he⟩ => ⟨(e, y.2), ?_⟩⟩
    exact Prod.ext he rfl
  let ends' : Fin nl' ⊕ Fin nd' ⊕ Fin nn' × Fin 3 ≃ Fin ne' × Bool :=
    (Equiv.ofInjective P hP).trans ((ends.subtypeEquiv fun x => (hPr x).trans ((hl x).symm.trans
      (hQr _).symm)).trans (Equiv.ofInjective Q hQ).symm)
  have hends : ∀ x, Q (ends' x) = ends (P x) := fun x =>
    congrArg Subtype.val ((Equiv.ofInjective Q hQ).apply_symm_apply _)
  have he1 : ∀ x, l (ends' x).1 = (ends (P x)).1 := fun x => congrArg Prod.fst (hends x)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨ends', ⟨fun c => hd c ▸ h1 _, fun c p hp => h2 _ p (hd c ▸ hp), fun _ => h3 _,
    fun _ => h4 _, fun _ => h5 _, fun x => ?_, fun c c' p p' hp hp' => ?_, fun _ => h8 _,
    fun _ => h9 _, fun _ => h10 _⟩, hends⟩
  · rw [Function.comp_apply, he1, h6, hc, hs, Function.comp_apply]
  · refine (h7 _ _ p p' (hd c ▸ hp) (hd c' ▸ hp')).trans (or_congr (and_congr_left' ?_) ?_)
    · exact (i.injective.sumMap (j.injective.sumMap k.injective)).eq_iff
    · constructor
      · rintro ⟨x, y, hxy, he, hx, hy, q, hq, rfl, rfl⟩
        obtain ⟨x, rfl⟩ := (hPr x).2 ⟨c, hx.symm⟩
        obtain ⟨y, rfl⟩ := (hPr y).2 ⟨c', hy.symm⟩
        have hinj := i.injective.sumMap (j.injective.sumMap k.injective)
        refine ⟨x, y, fun hh => hxy (congrArg P hh),
          l.injective ((he1 x).trans (he.trans (he1 y).symm)), hinj ((hc x).symm.trans hx),
          hinj ((hc y).symm.trans hy), q, hq, ?_, ?_⟩
        · rw [hs]
        · rw [hs, ← he1, Function.comp_apply]
      · rintro ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, rfl⟩
        refine ⟨P x, P y, hP.ne hxy, (he1 x).symm.trans ((congrArg l he).trans (he1 y)), hc x,
          hc y, q, hq, ?_, ?_⟩
        · rw [hs]
        · rw [hs, ← he1, Function.comp_apply]

end Clasper
