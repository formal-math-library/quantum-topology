/-
The skein-template walk on a system of arcs that embeds into another one.
-/
import Canon.Lemmas.Homfly.TemplateWalk

/-!
# Embeddings of systems of arcs and the skein-template walk

A system of arcs `N₁` embeds into a system `N₂` by injective maps `φ` of arcs and `ψ` of
crossings that commute with the data of the two systems.  If the walk on `N₂` only ever starts
new components on arcs in the image of `φ`, in the order in which the walk on `N₁` starts them,
then the two walks have the same leaves.

## Main statements

* `LinkPoly.Template.walk_embed`, `LinkPoly.Template.Walk_embed`,
  `LinkPoly.Template.Start_embed`: the walk on the larger system from the image of a state of
  the smaller one has the leaves of the walk on the smaller system.
* `LinkPoly.Template.find?_map_of_injective`: the hypothesis on the orders holds when the order
  of the larger system is the image of the order of the smaller one.
-/

namespace LinkPoly

namespace Template

open Function

variable {A₁ K₁ A₂ K₂ : Type*} [DecidableEq A₁] [DecidableEq K₁] [DecidableEq A₂] [DecidableEq K₂]

/-- The first arc of the image of a list that is outside `T₂` is the image of the first arc of
the list that is outside `T`, when `T₂` meets the image of `φ` in the image of `T`. -/
theorem find?_map_of_injective (φ : A₁ → A₂) (_hφ : Injective φ) (ord : List A₁) (T : List A₁)
    (T₂ : List A₂) (h : ∀ a, φ a ∈ T₂ ↔ a ∈ T) :
    (ord.map φ).find? (fun b => decide (b ∉ T₂)) =
      (ord.find? fun a => decide (a ∉ T)).map φ := by
  induction ord with
  | nil => rfl
  | cons a ord ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases ha : a ∈ T
    · have ha₂ : φ a ∈ T₂ := (h a).mpr ha
      rw [show decide (φ a ∉ T₂) = false from decide_eq_false (not_not.mpr ha₂),
        show decide (a ∉ T) = false from decide_eq_false (not_not.mpr ha)]
      exact ih
    · have ha₂ : φ a ∉ T₂ := fun h' => ha ((h a).mp h')
      rw [show decide (φ a ∉ T₂) = true from decide_eq_true ha₂,
        show decide (a ∉ T) = true from decide_eq_true ha]
      rfl

/-- The continuation of a walk on the larger system from the image of an arc is the
continuation of the walk on the smaller system. -/
theorem contWith_embed (φ : A₁ → A₂) (ord : List A₁) (ord₂ : List A₂)
    (hord : ∀ (T : List A₁) (T₂ : List A₂), (∀ a, φ a ∈ T₂ ↔ a ∈ T) →
      ord₂.find? (fun b => decide (b ∉ T₂)) = (ord.find? fun a => decide (a ∉ T)).map φ)
    {W₁ : List A₁ → A₁ → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)}
    {W₂ : List A₂ → A₂ → ℕ × ℕ × ℤ × ℕ → List (ℕ × ℕ × ℤ × ℕ)} {tr : List A₁} {tr₂ : List A₂}
    (htr : ∀ a, φ a ∈ tr₂ ↔ a ∈ tr) (h : ∀ a l, W₂ tr₂ (φ a) l = W₁ tr a l) (d' : A₁)
    (l : ℕ × ℕ × ℤ × ℕ) : contWith ord₂ W₂ tr₂ (φ d') l = contWith ord W₁ tr d' l := by
  unfold contWith
  by_cases hd : d' ∈ tr
  · rw [if_pos hd, if_pos ((htr d').mpr hd)]
    unfold startWith
    rw [hord tr tr₂ htr]
    cases ord.find? fun a => decide (a ∉ tr) with
    | none => rfl
    | some a => exact h a _
  · rw [if_neg hd, if_neg fun h' => hd ((htr d').mp h')]
    exact h d' l

/-- Let `φ` and `ψ` embed the system of arcs `N₁` into `N₂`, and let the order `ord₂` choose
the image of the arc that `ord` chooses, whenever the arcs walked correspond.  Then the walk on
`N₂` from the image of a state of `N₁` has the same leaves as the walk on `N₁`. -/
theorem walk_embed (N₁ : Net A₁ K₁) (N₂ : Net A₂ K₂) (φ : A₁ → A₂) (ψ : K₁ → K₂)
    (hφ : Injective φ) (hψ : Injective ψ) (hhit : ∀ a, N₂.hit (φ a) = ψ (N₁.hit a))
    (hstr : ∀ a, N₂.str (φ a) = φ (N₁.str a)) (hturn : ∀ a, N₂.turn (φ a) = φ (N₁.turn a))
    (hover : ∀ a, N₂.isOver (φ a) = N₁.isOver a) (hsign : ∀ k, N₂.sign (ψ k) = N₁.sign k)
    (ord : List A₁) (ord₂ : List A₂)
    (hord : ∀ (T : List A₁) (T₂ : List A₂), (∀ a, φ a ∈ T₂ ↔ a ∈ T) →
      ord₂.find? (fun b => decide (b ∉ T₂)) = (ord.find? fun a => decide (a ∉ T)).map φ) :
    ∀ (fuel : ℕ) (sp vis : List K₁) (sp₂ vis₂ : List K₂) (tr : List A₁) (tr₂ : List A₂) (d : A₁)
      (l : ℕ × ℕ × ℤ × ℕ), (∀ k, ψ k ∈ sp₂ ↔ k ∈ sp) → (∀ k, ψ k ∈ vis₂ ↔ k ∈ vis) →
      (∀ a, φ a ∈ tr₂ ↔ a ∈ tr) →
      walk N₂ ord₂ fuel sp₂ vis₂ tr₂ (φ d) l = walk N₁ ord fuel sp vis tr d l := by
  intro fuel
  induction fuel with
  | zero => intro sp vis sp₂ vis₂ tr tr₂ d l _ _ _; rfl
  | succ fuel ih =>
    intro sp vis sp₂ vis₂ tr tr₂ d l hsp hvis htr
    have htr' : ∀ a, φ a ∈ φ d :: tr₂ ↔ a ∈ d :: tr := fun a => by
      rw [List.mem_cons, List.mem_cons, hφ.eq_iff, htr a]
    have hvis' : ∀ k, ψ k ∈ ψ (N₁.hit d) :: vis₂ ↔ k ∈ N₁.hit d :: vis := fun k => by
      rw [List.mem_cons, List.mem_cons, hψ.eq_iff, hvis k]
    have hsp' : ∀ k, ψ k ∈ ψ (N₁.hit d) :: sp₂ ↔ k ∈ N₁.hit d :: sp := fun k => by
      rw [List.mem_cons, List.mem_cons, hψ.eq_iff, hsp k]
    rw [walk_succ, walk_succ]
    unfold stepWith
    rw [hhit, hstr, hturn, hover, hsign]
    by_cases h1 : N₁.hit d ∈ sp
    · rw [if_pos h1, if_pos ((hsp _).mpr h1)]
      exact contWith_embed φ ord ord₂ hord htr'
        (fun a l => ih sp _ sp₂ _ _ _ a l hsp hvis' htr') _ _
    · rw [if_neg h1, if_neg fun h => h1 ((hsp _).mp h)]
      by_cases h2 : N₁.hit d ∈ vis ∨ N₁.isOver d = true
      · rw [if_pos h2, if_pos (h2.imp_left (hvis _).mpr)]
        exact contWith_embed φ ord ord₂ hord htr'
          (fun a l => ih sp _ sp₂ _ _ _ a l hsp hvis' htr') _ _
      · rw [if_neg h2, if_neg fun h => h2 (h.imp_left (hvis _).mp)]
        exact congrArg₂ (· ++ ·)
          (contWith_embed φ ord ord₂ hord htr'
            (fun a l => ih sp _ sp₂ _ _ _ a l hsp hvis' htr') _ _)
          (contWith_embed φ ord ord₂ hord htr'
            (fun a l => ih _ _ _ _ _ _ a l hsp' hvis' htr') _ _)

section Fintype

variable [Fintype A₁] [Fintype A₂]

/-- The walk on the larger system from the image of a state of the smaller one, before an arc. -/
theorem Walk_embed (N₁ : Net A₁ K₁) (N₂ : Net A₂ K₂) (φ : A₁ → A₂) (ψ : K₁ → K₂)
    (hφ : Injective φ) (hψ : Injective ψ) (hhit : ∀ a, N₂.hit (φ a) = ψ (N₁.hit a))
    (hstr : ∀ a, N₂.str (φ a) = φ (N₁.str a)) (hturn : ∀ a, N₂.turn (φ a) = φ (N₁.turn a))
    (hover : ∀ a, N₂.isOver (φ a) = N₁.isOver a) (hsign : ∀ k, N₂.sign (ψ k) = N₁.sign k)
    (ord : List A₁) (ord₂ : List A₂)
    (hord : ∀ (T : List A₁) (T₂ : List A₂), (∀ a, φ a ∈ T₂ ↔ a ∈ T) →
      ord₂.find? (fun b => decide (b ∉ T₂)) = (ord.find? fun a => decide (a ∉ T)).map φ)
    (sp vis : List K₁) (sp₂ vis₂ : List K₂) (tr : List A₁) (tr₂ : List A₂) {d : A₁}
    (l : ℕ × ℕ × ℤ × ℕ) (hsp : ∀ k, ψ k ∈ sp₂ ↔ k ∈ sp) (hvis : ∀ k, ψ k ∈ vis₂ ↔ k ∈ vis)
    (htr : ∀ a, φ a ∈ tr₂ ↔ a ∈ tr) (hd : d ∉ tr) :
    Walk N₂ ord₂ sp₂ vis₂ tr₂ (φ d) l = Walk N₁ ord sp vis tr d l := by
  have hd₂ : φ d ∉ tr₂ := fun h => hd ((htr d).mp h)
  rw [← walk_eq_Walk N₂ ord₂ (Fintype.card A₁ + Fintype.card A₂) sp₂ vis₂ tr₂ (φ d) l hd₂
      (by omega),
    ← walk_eq_Walk N₁ ord (Fintype.card A₁ + Fintype.card A₂) sp vis tr d l hd (by omega)]
  exact walk_embed N₁ N₂ φ ψ hφ hψ hhit hstr hturn hover hsign ord ord₂ hord _ sp vis sp₂ vis₂
    tr tr₂ d l hsp hvis htr

/-- The walk on the larger system from the image of a state of the smaller one, before a new
component. -/
theorem Start_embed (N₁ : Net A₁ K₁) (N₂ : Net A₂ K₂) (φ : A₁ → A₂) (ψ : K₁ → K₂)
    (hφ : Injective φ) (hψ : Injective ψ) (hhit : ∀ a, N₂.hit (φ a) = ψ (N₁.hit a))
    (hstr : ∀ a, N₂.str (φ a) = φ (N₁.str a)) (hturn : ∀ a, N₂.turn (φ a) = φ (N₁.turn a))
    (hover : ∀ a, N₂.isOver (φ a) = N₁.isOver a) (hsign : ∀ k, N₂.sign (ψ k) = N₁.sign k)
    (ord : List A₁) (ord₂ : List A₂)
    (hord : ∀ (T : List A₁) (T₂ : List A₂), (∀ a, φ a ∈ T₂ ↔ a ∈ T) →
      ord₂.find? (fun b => decide (b ∉ T₂)) = (ord.find? fun a => decide (a ∉ T)).map φ)
    (sp vis : List K₁) (sp₂ vis₂ : List K₂) (tr : List A₁) (tr₂ : List A₂)
    (l : ℕ × ℕ × ℤ × ℕ) (hsp : ∀ k, ψ k ∈ sp₂ ↔ k ∈ sp) (hvis : ∀ k, ψ k ∈ vis₂ ↔ k ∈ vis)
    (htr : ∀ a, φ a ∈ tr₂ ↔ a ∈ tr) :
    Start N₂ ord₂ sp₂ vis₂ tr₂ l = Start N₁ ord sp vis tr l := by
  rw [Start_eq, Start_eq, hord tr tr₂ htr]
  cases hf : ord.find? fun a => decide (a ∉ tr) with
  | none => rfl
  | some a =>
    have ha : a ∉ tr := by simpa using List.find?_some hf
    exact Walk_embed N₁ N₂ φ ψ hφ hψ hhit hstr hturn hover hsign ord ord₂ hord sp vis sp₂ vis₂
      tr tr₂ l hsp hvis htr ha

end Fintype

end Template

end LinkPoly
