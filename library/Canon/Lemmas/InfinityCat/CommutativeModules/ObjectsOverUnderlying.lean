import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The objects over a full subcategory of a commutative module

For a set `Q` of objects of the underlying infinity-category of a module over a symmetric monoidal
infinity-category, the objects whose entry, the acting points being forgotten, lies in `Q` are
closed under the ends of coCartesian edges as soon as `Q` is closed under the action of one point.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `InfinityCat.objectsOverUnderlying`, `InfinityCat.isPushforwardClosed_objectsOverUnderlying`
* `InfinityCat.mem_objectsOverUnderlying_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- The map that sends every point to the base point. -/
abbrev MarkedFin.forgetPoints (m : ℕ) : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of 0 :=
  fun _ => MarkedPos.base

/-- The map that sends one point to the marked one. -/
abbrev MarkedFin.markOne : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0 :=
  fun _ => MarkedPos.marked ()

/-- Every map to the set without points merges its acting points into one that then acts. -/
theorem MarkedFin.exists_eq_comp_markOne {n : ℕ}
    (g : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) :
    ∃ g' : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 1,
      g = g' ≫ MarkedFin.markOne.{u} ∧
        g' ≫ MarkedFin.forgetPoints.{u} 1 = MarkedFin.forgetPoints.{u} n := by
  refine ⟨fun i => match g i with
    | none => MarkedPos.base
    | some (Sum.inl _) => MarkedPos.elem (0 : Fin 1)
    | some (Sum.inr j) => (j : Fin 0).elim0, funext fun i => ?_, funext fun i => ?_⟩
  · change g i = MarkedPos.bind _ MarkedFin.markOne.{u}
    rcases h : g i with _ | ⟨⟨⟩⟩ | j
    · simp only [h]; rfl
    · simp only [h]; rfl
    · exact (j : Fin 0).elim0
  · change MarkedPos.bind _ (MarkedFin.forgetPoints.{u} 1) = MarkedPos.base
    rcases h : g i with _ | ⟨⟨⟩⟩ | j
    · simp only [h]; rfl
    · simp only [h]; rfl
    · exact (j : Fin 0).elim0

variable {M : SSet.{u}}

/-- The objects of a module whose entry, the acting points being forgotten, lies in `Q`. -/
def objectsOverUnderlying (s : M ⟶ NMarked.{u} Unit) (Q : Set (M _⦋0⦌)) : Set (M _⦋0⦌) :=
  {w | ∀ (n : ℕ) (e : M _⦋1⦌), s.app _ e = (NMarked.forgetEdge Unit n).edge →
    IsCoCartesianEdge s e → M.δ 1 e = w → M.δ 0 e ∈ Q}

variable {s : M ⟶ NMarked.{u} Unit} {Q : Set (M _⦋0⦌)}

/-- Two coCartesian edges with one source over one edge have equivalent ends. -/
theorem exists_isInvertibleEdge_ends (hs : IsCoCartesianFibration s) {e e₁ : M _⦋1⦌}
    (he : IsCoCartesianEdge s e) (he₁ : IsCoCartesianEdge s e₁) (h : M.δ 1 e = M.δ 1 e₁)
    (hp : s.app _ e = s.app _ e₁) : ∃ g : Edge (M.δ 0 e) (M.δ 0 e₁), IsInvertibleEdge g := by
  have := hs.1
  have : InnerFibration (X := M) (Y := nerve (MarkedFin.{u} Unit)) s := hs.1
  have : Quasicategory M :=
    SSet.quasicategory_of_innerFibration (X := M) (Y := nerve (MarkedFin.{u} Unit)) s
  obtain ⟨-, g, -, -, hg⟩ := IsCoCartesianEdge.exists_comparison (p := (s : M ⟶ nerve _))
    (e := Edge.mk' e) he (e₁ := Edge.mk e₁ h.symm rfl) he₁ hp
  exact ⟨g, (isInvertibleEdge_iff_edge g).2 ((SSet.isInvertibleEdge_iff_isIso_homMk g).2 hg)⟩

/-- Composable coCartesian edges have a coCartesian composite over the composite. -/
theorem exists_coCartesian_edge_composite (hs : IsCoCartesianFibration s)
    {a b c : MarkedFin.{u} Unit} (f : a ⟶ b) (g : b ⟶ c) {e e' : M _⦋1⦌}
    (he : IsCoCartesianEdge s e) (he' : IsCoCartesianEdge s e')
    (hf : s.app _ e = (nerve.edgeMk f).edge)
    (hg : s.app _ e' = (nerve.edgeMk g).edge) (h : M.δ 0 e = M.δ 1 e') :
    ∃ l : M _⦋1⦌, IsCoCartesianEdge s l ∧ s.app _ l = (nerve.edgeMk (f ≫ g)).edge ∧
      M.δ 1 l = M.δ 1 e ∧ M.δ 0 l = M.δ 0 e' := by
  have : InnerFibration (X := M) (Y := nerve (MarkedFin.{u} Unit)) s := hs.1
  have : Quasicategory M :=
    SSet.quasicategory_of_innerFibration (X := M) (Y := nerve (MarkedFin.{u} Unit)) s
  let a₁ : Edge (M.δ 1 e) (M.δ 0 e) := Edge.mk' e
  let a₂ : Edge (M.δ 0 e) (M.δ 0 e') := Edge.mk e' h.symm rfl
  obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a₁.toTruncated ≫ HomotopyCategory.homMk a₂.toTruncated)
  obtain ⟨c'⟩ := (TwoCells.nonempty_compStruct_iff a₁ a₂ l).2 hl.symm
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  refine ⟨l.edge, c'.d₁ ▸ IsCoCartesianEdge.long_of_triangle hs.1 c'.simplex (c'.d₂.symm ▸ he)
    (c'.d₀.symm ▸ he'), ?_, l.src_eq, l.tgt_eq⟩
  have e₂ : (nerve (MarkedFin.{u} Unit)).δ 2 (s.app _ c'.simplex) =
      (nerve (MarkedFin.{u} Unit)).δ 2 (ComposableArrows.mk₂ f g) :=
    (δ_naturality_apply s 2 _).symm.trans ((congrArg (s.app _) c'.d₂).trans
      (hf.trans (nerve.δ₂_mk₂_eq f g).symm))
  have e₀ : (nerve (MarkedFin.{u} Unit)).δ 0 (s.app _ c'.simplex) =
      (nerve (MarkedFin.{u} Unit)).δ 0 (ComposableArrows.mk₂ f g) :=
    (δ_naturality_apply s 0 _).symm.trans ((congrArg (s.app _) c'.d₀).trans
      (hg.trans (nerve.δ₀_mk₂_eq f g).symm))
  rw [← c'.d₁]
  exact (δ_naturality_apply s 1 _).trans
    ((congrArg ((nerve (MarkedFin.{u} Unit)).δ 1) (nerve_ext_two e₂ e₀)).trans
      (nerve.δ₁_mk₂_eq f g))

section

variable (hs : IsCoCartesianFibration s)
  (hiso : ∀ {x y : M _⦋0⦌} (g : Edge x y), s.app _ x = NMarked.pt 0 → IsInvertibleEdge g →
    x ∈ Q → y ∈ Q)
  (hact : ∀ e e' : M _⦋1⦌, s.app _ e = (nerve.edgeMk (MarkedFin.forgetPoints.{u} 1)).edge →
    s.app _ e' = (nerve.edgeMk MarkedFin.markOne.{u}).edge → IsCoCartesianEdge s e →
    IsCoCartesianEdge s e' → M.δ 1 e = M.δ 1 e' → M.δ 0 e ∈ Q → M.δ 0 e' ∈ Q)

omit hs in
/-- The end of an edge over an edge to the set without points lies over it. -/
theorem app_δ_zero_eq_pt {n : ℕ} {e : M _⦋1⦌}
    {g : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0}
    (h : s.app _ e = (nerve.edgeMk g).edge) : s.app _ (M.δ 0 e) = NMarked.pt 0 := by
  rw [δ_naturality_apply, h]
  exact (nerve.edgeMk g).tgt_eq

include hs hiso in
/-- Membership is read on any coCartesian edge that forgets all points. -/
theorem mem_objectsOverUnderlying_iff {n : ℕ} {e : M _⦋1⦌}
    (he : s.app _ e = (nerve.edgeMk (MarkedFin.forgetPoints.{u} n)).edge)
    (hc : IsCoCartesianEdge s e) :
    M.δ 1 e ∈ objectsOverUnderlying s Q ↔ M.δ 0 e ∈ Q := by
  refine ⟨fun h => h n e he hc rfl, fun h m e' he' hc' hsrc => ?_⟩
  have hmn : m = n := by
    have := congrArg (fun w => s.app _ w) hsrc
    simp only [δ_naturality_apply] at this
    rw [he, he'] at this
    have h₂ := ((NMarked.forgetEdge Unit m).src_eq.symm.trans this).trans
      (nerve.edgeMk (MarkedFin.forgetPoints.{u} n)).src_eq
    exact congrArg (fun v => (nerveEquiv v).card) h₂
  subst hmn
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_ends hs hc hc' hsrc.symm (he.trans he'.symm)
  exact hiso g (app_δ_zero_eq_pt he) hg h

include hs hiso hact in
/-- **The objects over a part closed under the action are closed under coCartesian ends.** -/
theorem isPushforwardClosed_objectsOverUnderlying :
    IsPushforwardClosed s (objectsOverUnderlying s Q) := by
  intro e hce hw n f hf hcf hsrc
  obtain ⟨m, hm⟩ : ∃ m, s.app _ (M.δ 1 e) = NMarked.pt m :=
    ⟨(nerveEquiv (s.app _ (M.δ 1 e))).card, (nerveEquiv.symm_apply_apply _).symm⟩
  have hn : s.app _ (M.δ 0 e) = NMarked.pt n := by
    rw [← hsrc, δ_naturality_apply, hf]
    exact (NMarked.forgetEdge Unit n).src_eq
  obtain ⟨φ, hφ⟩ : ∃ φ : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n,
      s.app _ e = (nerve.edgeMk φ).edge := by
    obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective (C := MarkedFin.{u} Unit)
      (x := MarkedFin.of m) (y := MarkedFin.of n)
      (Edge.mk (s.app _ e) ((δ_naturality_apply s 1 e).symm.trans hm)
        ((δ_naturality_apply s 0 e).symm.trans hn))
    exact ⟨φ, congrArg Edge.edge hφ.symm⟩
  obtain ⟨l, hl, hlg, hl₁, hl₀⟩ := exists_coCartesian_edge_composite hs φ
    (MarkedFin.forgetPoints.{u} n) hce hcf hφ hf hsrc.symm
  obtain ⟨g', hg, hg'⟩ := MarkedFin.exists_eq_comp_markOne.{u} (φ ≫ MarkedFin.forgetPoints.{u} n)
  obtain ⟨e₁, h₁, he₁, hc₁⟩ := hs.2 (M.δ 1 e) (nerve.edgeMk g').edge
    ((nerve.edgeMk g').src_eq.trans hm.symm)
  have hv : s.app _ (M.δ 0 e₁) = NMarked.pt 1 := by
    rw [δ_naturality_apply, he₁]
    exact (nerve.edgeMk g').tgt_eq
  obtain ⟨e₂, h₂, he₂, hc₂⟩ := hs.2 (M.δ 0 e₁) (nerve.edgeMk MarkedFin.markOne.{u}).edge
    ((nerve.edgeMk MarkedFin.markOne.{u}).src_eq.trans hv.symm)
  obtain ⟨e₃, h₃, he₃, hc₃⟩ := hs.2 (M.δ 0 e₁) (nerve.edgeMk (MarkedFin.forgetPoints.{u} 1)).edge
    ((nerve.edgeMk (MarkedFin.forgetPoints.{u} 1)).src_eq.trans hv.symm)
  obtain ⟨l₃, hl₃, hl₃g, hl₃₁, hl₃₀⟩ := exists_coCartesian_edge_composite hs g'
    (MarkedFin.forgetPoints.{u} 1) hc₁ hc₃ he₁ he₃ h₃.symm
  obtain ⟨l₂, hl₂, hl₂g, hl₂₁, hl₂₀⟩ := exists_coCartesian_edge_composite hs g'
    MarkedFin.markOne.{u} hc₁ hc₂ he₁ he₂ h₂.symm
  have hQ : M.δ 0 e₂ ∈ Q := by
    refine hact e₃ e₂ he₃ he₂ hc₃ hc₂ (h₃.trans h₂.symm) ?_
    rw [← hl₃₀]
    exact hw m l₃ (hl₃g.trans (congrArg (fun g => (nerve.edgeMk g).edge) hg')) hl₃
      (hl₃₁.trans h₁)
  obtain ⟨k, hk⟩ := exists_isInvertibleEdge_ends hs hl₂ hl ((hl₂₁.trans h₁).trans hl₁.symm)
    (hl₂g.trans (by rw [← hg, hlg]))
  rw [← hl₀]
  exact hiso k (app_δ_zero_eq_pt hl₂g) hk (hl₂₀.symm ▸ hQ)

end

end InfinityCat
