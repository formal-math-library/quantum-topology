/-
Translating diagrams of one presentation into those of another with other objects and letters.
-/
import Canon.Lemmas.Bicategory.PresentedSubst

/-!
# Translation of diagrams

A map of letters and, for every generator and every object of a second presentation, a
combination of diagrams in the second presentation give a translation of diagrams: a layer is
sent to the image of its generator at the object reached by the letters below it.  When the
relations at compatible objects go to relations, all 2-morphisms that vanish do.

* `FoamCat.cellTranslate`: the translation seen from an object.
* `FoamCat.cellTranslate_whisk`: it commutes with writing words on both sides.
* `FoamCat.cellTranslate_mem_ideal`: it respects relations.
-/

universe u₁ u₂ u₃ v₁ v₂ v₃ w

open PresentedBicategory

noncomputable section

namespace FoamCat

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {X' : Type v₁} {L' : Type v₂} {G' : Type v₃}
  {k : Type w} [CommRing k] {act' : L' → X' → X'} (f : L → L')
  (θ : G → X' → PreCell k L' G')

variable (act') in
/-- The translation of diagrams seen from the object `y`. -/
def cellTranslate (y : X') : PreCell k L G →ₐ[k] PreCell k L' G' :=
  FreeAlgebra.lift k fun l =>
    whisk k (l.1.map f) (l.2.2.map f) (θ l.2.1 (wordAct act' (l.2.2.map f) y))

/-- The translation of a layer. -/
theorem cellTranslate_ι (y : X') (l : Layer L G) :
    cellTranslate act' f θ y (FreeAlgebra.ι k l) =
      whisk k (l.1.map f) (l.2.2.map f) (θ l.2.1 (wordAct act' (l.2.2.map f) y)) :=
  FreeAlgebra.lift_ι_apply _ l

/-- The translation commutes with writing words on both sides. -/
theorem cellTranslate_whisk (y : X') (u v : List L) (m : PreCell k L G) :
    cellTranslate act' f θ y (whisk k u v m) =
      whisk k (u.map f) (v.map f)
        (cellTranslate act' f θ (wordAct act' (v.map f) y) m) := by
  have h : (cellTranslate act' f θ y).comp (whisk k u v) =
      (whisk k (u.map f) (v.map f)).comp
        (cellTranslate act' f θ (wordAct act' (v.map f) y)) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [cellTranslate_ι, whisk_whisk, wordAct_append]
  exact DFunLike.congr_fun h m

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {reg' : G' → X'} {dom' cod' : G' → List L'}
  {R : X → List L → List L → Set (PreCell k L G)}
  {R' : X' → List L' → List L' → Set (PreCell k L' G')}
  {f} {θ} {C : X → X' → Prop}
  (hC : ∀ l a y, C a y → C (act l a) (act' (f l) y))
  (hθ : ∀ g y, C (reg g) y →
    θ g y ∈ cells k act' reg' dom' cod' y ((dom g).map f) ((cod g).map f))

/-- A combination of diagrams between words that act differently is zero. -/
theorem eq_zero_of_mem_cells_of_wordAct_ne {a : X} {u v : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a u v) (h : wordAct act u a ≠ wordAct act v a) : m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, -⟩ := hm
    exact absurd hd.wordAct_eq h
  | zero => rfl
  | add m m' _ _ ih ih' => rw [ih, ih', add_zero]
  | smul c m _ ih => rw [ih, smul_zero]

include hC in
/-- Compatibility of objects is kept by words. -/
theorem compatible_wordAct {a : X} {y : X'} (h : C a y) :
    ∀ w : List L, C (wordAct act w a) (wordAct act' (w.map f) y)
  | [] => h
  | l :: w => hC l _ _ (compatible_wordAct h w)

include hC hθ

/-- The translation of a combination of diagrams is one of diagrams. -/
theorem cellTranslate_mem_cells {a : X} {y : X'} (hy : C a y) {u v : List L}
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a u v) :
    cellTranslate act' f θ y m ∈ cells k act' reg' dom' cod' y (u.map f) (v.map f) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing u with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using
        one_mem_cells (k := k) (act := act') (reg := reg') (dom := dom') (cod := cod') y
          (u.map f)
    | cons l d ih =>
      obtain ⟨h1, -, h3, h4⟩ := hd
      rw [List.map_cons, List.prod_cons, map_mul, cellTranslate_ι]
      refine mul_mem_cells ?_ (ih h4)
      subst h3
      have hc := compatible_wordAct hC hy l.2.2
      rw [← h1] at hc
      simpa only [List.map_append] using whisk_mem_cells _ _ (hθ _ _ hc)
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- The translation sends interchanges to relations. -/
theorem cellTranslate_exch_mem_ideal {a : X} {y : X'} (hy : C a y) {u v : List L}
    {ρ : PreCell k L G} (hρ : ρ ∈ exch k act reg dom cod a u v) :
    cellTranslate act' f θ y ρ ∈
      ideal k act' reg' dom' cod' R' y (u.map f) (v.map f) := by
  obtain ⟨p, g, q, g', r, ⟨h1, -, h3, h4, h5, -, h7⟩, -, rfl⟩ := hρ
  rw [isDiag_nil_iff] at h7
  dsimp only at h1 h3 h4 h5 h7
  set y₁ := wordAct act' (r.map f) y with hy₁
  have hc₁ : C (reg g') y₁ := by
    rw [h4]
    exact compatible_wordAct hC hy r
  set y₂ := wordAct act' ((q ++ dom g' ++ r).map f) y with hy₂
  have hc₂ : C (reg g) y₂ := by
    rw [h1]
    exact compatible_wordAct hC hy _
  have hg' : whisk k [] (r.map f) (θ g' y₁) ∈ cells k act' reg' dom' cod' y
      ((dom g').map f ++ r.map f) ((cod g').map f ++ r.map f) :=
    whisk_right_mem_cells (r.map f) rfl (hθ _ _ hc₁)
  have hy₂' : y₂ = wordAct act' (q.map f) (wordAct act' ((dom g').map f ++ r.map f) y) := by
    rw [hy₂, ← wordAct_append, List.map_append, List.map_append, List.append_assoc]
  have hg : whisk k (p.map f) (q.map f) (θ g y₂) ∈ cells k act' reg' dom' cod'
      (wordAct act' ((dom g').map f ++ r.map f) y)
      (p.map f ++ (dom g).map f ++ q.map f) (p.map f ++ (cod g).map f ++ q.map f) :=
    whisk_mem_cells _ _ (hy₂' ▸ hθ _ _ hc₂)
  have key := exchange_mem_ideal (R := R') hg' hg
  rw [whisk_whisk, whisk_whisk, whisk_whisk, whisk_whisk] at key
  have hreg : wordAct act' ((cod g').map f ++ r.map f) y =
      wordAct act' ((dom g').map f ++ r.map f) y ∨ θ g' y₁ = 0 := by
    by_cases h : wordAct act' ((cod g').map f) y₁ = wordAct act' ((dom g').map f) y₁
    · left
      rw [wordAct_append, wordAct_append]
      exact h
    · exact Or.inr (eq_zero_of_mem_cells_of_wordAct_ne (hθ _ _ hc₁) (Ne.symm h))
  subst h3 h7
  rw [map_sub, map_mul, map_mul, cellTranslate_ι, cellTranslate_ι, cellTranslate_ι,
    cellTranslate_ι]
  dsimp only
  rw [← hy₁, ← hy₂]
  rcases hreg with hreg | h0
  · have e : wordAct act' ((q ++ cod g' ++ r).map f) y = y₂ := by
      rw [hy₂', ← hreg, ← wordAct_append, List.map_append, List.map_append, List.append_assoc]
    rw [e]
    simpa only [List.map_append, List.append_assoc, List.nil_append, List.append_nil] using key
  · simp [h0]

/-- **The translation respects relations**, when it does so for the given ones. -/
theorem cellTranslate_mem_ideal
    (hR : ∀ a y u v ρ, C a y → ρ ∈ R a u v → ρ ∈ cells k act reg dom cod a u v →
      cellTranslate act' f θ y ρ ∈ ideal k act' reg' dom' cod' R' y (u.map f) (v.map f))
    {a : X} {y : X'} (hy : C a y) {u v : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a u v) :
    cellTranslate act' f θ y m ∈ ideal k act' reg' dom' cod' R' y (u.map f) (v.map f) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨p, q, u', v', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul, cellTranslate_whisk]
    have hc := compatible_wordAct hC hy q
    have hρ' : cellTranslate act' f θ (wordAct act' (q.map f) y) ρ ∈
        ideal k act' reg' dom' cod' R' (wordAct act' (q.map f) y) (u'.map f) (v'.map f) := by
      rcases hρR with hρR | hρR
      · exact hR _ _ _ _ _ hc hρR hρ
      · exact cellTranslate_exch_mem_ideal hC hθ hc hρR
    refine mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (cellTranslate_mem_cells hC hθ hy hα) ?_)
      (cellTranslate_mem_cells hC hθ hy hβ)
    simpa only [List.map_append] using whisk_mem_ideal (p.map f) (q.map f) hρ'
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end FoamCat
