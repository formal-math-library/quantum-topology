import Canon.Lemmas.FurtherTheory.StolzTeichner.GlobalFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.Quotient
import Canon.Lemmas.FurtherTheory.StolzTeichner.ReducedManifold

/-!
# Functions near a compact subset of a supermanifold

## Main results

* `FurtherTheory.CSManifold.exists_function_near`: functions near the points of a compact subset
  that agree near each of its points are restrictions of one function.
-/

open TopologicalSpace Set Filter Topology

universe u

namespace FurtherTheory.CSManifold

variable {M : CSManifold.{u}} {K : Set M.space}

/-- A local condition determines a function near a compact subset if it does so near each point. -/
theorem exists_function_near (hK : IsCompact K)
    {P : ∀ {U : Opens M.space}, M.functions U → M.space → Prop}
    (hr : ∀ {U V : Opens M.space} (h : V ≤ U) (a : M.functions U) {x}, x ∈ V →
      (P (M.restrict h a) x ↔ P a x))
    (he : ∀ x ∈ K, ∃ (U : Opens M.space) (a : M.functions U), x ∈ U ∧ ∀ y ∈ K, y ∈ U → P a y)
    (hu : ∀ {U : Opens M.space} (a b : M.functions U), ∀ x ∈ K, x ∈ U → P a x → P b x →
      ∃ (V : Opens M.space) (h : V ≤ U), x ∈ V ∧ M.restrict h a = M.restrict h b) :
    ∃ (U : Opens M.space) (a : M.functions U), K ⊆ U ∧ ∀ x ∈ K, P a x := by
  choose! U a hU ha using he
  have hT : ∀ x ∈ K, ∃ T ∈ 𝓝 x, IsClosed T ∧ T ⊆ U x := fun x hx =>
    exists_mem_nhds_isClosed_subset ((U x).2.mem_nhds (hU x hx))
  choose! T hTx hTc hTU using hT
  obtain ⟨s, hs, hsK⟩ := hK.elim_nhds_subcover (fun x => interior (T x))
    fun x hx => interior_mem_nhds.2 (hTx x hx)
  let E (x y w : M.space) : Prop := ∃ (V : Opens M.space) (h : V ≤ U x) (h' : V ≤ U y), w ∈ V ∧
    M.restrict h (a x) = M.restrict h' (a y)
  have hE : ∀ y ∈ K, ∀ x ∈ s, ∀ᶠ w in 𝓝 y, w ∈ T x → E x y w := fun y hy x hx => by
    by_cases hyx : y ∈ T x
    · have hyU : y ∈ U x ⊓ U y := ⟨hTU x (hs x hx) hyx, hU y hy⟩
      obtain ⟨V, hV, hyV, e⟩ := hu (M.restrict inf_le_left (a x)) (M.restrict inf_le_right (a y)) y
        hy hyU ((hr _ _ hyU).2 (ha x (hs x hx) y hy hyU.1)) ((hr _ _ hyU).2 (ha y hy y hy hyU.2))
      rw [M.restrict_restrict, M.restrict_restrict] at e
      filter_upwards [V.2.mem_nhds hyV] with w hw _
      exact ⟨V, _, _, hw, e⟩
    · filter_upwards [(hTc x (hs x hx)).isOpen_compl.mem_nhds hyx] with w hw h
      exact (hw h).elim
  let O (y : K) : Opens M.space :=
    ⟨interior {w | w ∈ U y ∧ (∃ x ∈ s, w ∈ T x) ∧ ∀ x ∈ s, w ∈ T x → E x y w}, isOpen_interior⟩
  have hO (y : K) : O y ≤ U y := fun w hw => (interior_subset hw).1
  have hyO (y : K) : y.1 ∈ O y := mem_interior_iff_mem_nhds.2 (by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hsK y.2)
    filter_upwards [(U y).2.mem_nhds (hU y y.2), mem_interior_iff_mem_nhds.1 hyx,
      (eventually_all_finset s).2 (hE y y.2)] with w h₁ h₂ h₃
    exact ⟨h₁, ⟨x, hx, h₂⟩, h₃⟩)
  obtain ⟨b, hb, -⟩ := existsUnique_glue (M := M) (U := ⨆ y, O y) (W := O) (le_iSup O)
    (fun x hx => Opens.mem_iSup.1 hx) (fun y => M.restrict (hO y) (a y)) fun y y' =>
      eq_of_locally_eq fun w hw => by
        obtain ⟨-, ⟨x, hx, hwx⟩, h⟩ := interior_subset hw.1
        obtain ⟨V, hV, hV', hwV, e⟩ := h x hx hwx
        obtain ⟨V₁, hV₁, hV₁', hwV₁, e₁⟩ := (interior_subset hw.2).2.2 x hx hwx
        refine ⟨O y ⊓ O y' ⊓ (V ⊓ V₁), inf_le_left, ⟨hw, hwV, hwV₁⟩, ?_⟩
        have e' := congrArg (M.restrict (inf_le_right.trans inf_le_left :
          O y ⊓ O y' ⊓ (V ⊓ V₁) ≤ V)) e
        have e₁' := congrArg (M.restrict (inf_le_right.trans inf_le_right :
          O y ⊓ O y' ⊓ (V ⊓ V₁) ≤ V₁)) e₁
        simp only [M.restrict_restrict] at e' e₁' ⊢
        exact e'.symm.trans e₁'
  refine ⟨_, b, fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyO _⟩, fun y hy => ?_⟩
  rw [← hr (le_iSup O ⟨y, hy⟩) b (hyO _), hb, hr _ _ (hyO _)]
  exact ha y hy y hy (hU y hy)

end FurtherTheory.CSManifold
