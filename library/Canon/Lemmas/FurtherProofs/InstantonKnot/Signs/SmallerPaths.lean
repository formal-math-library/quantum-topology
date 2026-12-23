/-
Framings of linear maps on a smaller space of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderFamily

/-!
# Borders on a smaller space

The sections in `U₁` decay faster than those in `U`.  Let solutions with fast decaying right-hand
side decay fast.  Then a border with fast decaying vectors frames a linear map on `U` if and only if
it does so on `U₁`, and transport along a family of maps gives the same sign on both spaces.

## Main definition

* `FurtherProofs.InstantonKnot.Gains U U₁ D`: solutions in `U` lie in `U₁` if the right-hand sides
  do.

## Main results

* `FurtherProofs.InstantonKnot.Gains.isFraming`: framings on the smaller space.
* `FurtherProofs.InstantonKnot.relSign_eq_of_le`: their relative signs.
* `FurtherProofs.InstantonKnot.WeakSpaces.RealisesFamily.transportSign_of_le`: **transport** on
  the larger space.
-/

open Set Filter Topology Module
open SingularInstanton (Border TransportSign relSign)
open SingularInstanton.Border (solve extend)

noncomputable section

namespace FurtherProofs.InstantonKnot

open ContinuousLinearMap (IsFredholm)

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U U₁ : Submodule ℝ X} {Q₀ : Set (X → ℝ)} {D : X → X}
  {b f g : Border X X}

/-- Solutions in `U` lie in `U₁` if the right-hand sides do. -/
def Gains (U U₁ : Submodule ℝ X) (D : X → X) : Prop := ∀ u ∈ U, D u ∈ U₁ → u ∈ U₁

/-- **A border with vectors in the smaller space** frames a map there. -/
theorem Gains.isFraming (h : Gains U U₁ D) (hU : U₁ ≤ U) (hb : b.IsFraming D U U Q₀)
    (hψ : ∀ j, b.ψ j ∈ U₁) : b.IsFraming D U₁ U₁ Q₀ := by
  refine ⟨hψ, hb.2.1, fun u hu v hv => hb.2.2.1 u (hU hu) v (hU hv),
    fun c u hu => hb.2.2.2.1 c u (hU hu), fun f hf y => ?_⟩
  obtain ⟨x, ⟨hx, hx'⟩, h1⟩ := hb.2.2.2.2 f (hU hf) y
  refine ⟨x, ⟨h _ hx ?_, hx'⟩, fun z hz => h1 z ⟨hU hz.1, hz.2⟩⟩
  rw [eq_sub_of_add_eq (congrArg Prod.fst hx' : D x.1 + ∑ j, x.2 j • b.ψ j = f)]
  exact sub_mem hf (sum_mem fun j _ => U₁.smul_mem _ (hψ j))

/-- **The relative sign** of two borders which frame a map on both spaces. -/
theorem relSign_eq_of_le (hU : U₁ ≤ U) (hf : f.IsFraming D U U Q₀) (hg : g.IsFraming D U U Q₀)
    (hf₁ : f.IsFraming D U₁ U₁ Q₀) (hg₁ : g.IsFraming D U₁ U₁ Q₀) :
    relSign D U₁ U₁ Q₀ f g = relSign D U U Q₀ f g := by
  rw [relSign, relSign]
  split_ifs with h1 h2 h2
  · have key {μ ν : ℕ} (hμ : μ = g.m + f.m) (hν : ν = g.n + f.m) {w : X} (hw : w ∈ U₁)
        (y : Fin ν → ℝ) : solve D U₁ (g.padψ μ) (g.padQ ν) (g.padM μ ν) (w, y) =
          solve D U (g.padψ μ) (g.padQ ν) (g.padM μ ν) (w, y) := by
      subst hμ hν
      obtain ⟨x, hx, -⟩ := hg₁.existsUnique_pad f.m hw y
      rw [Border.solve_eq (hg₁.existsUnique_pad f.m hw y) hx,
        Border.solve_eq (hg.existsUnique_pad f.m (hU hw) y) ⟨hU hx.1, hx.2⟩]
    have hψ {b : Border X X} (hb : b.IsFraming D U₁ U₁ Q₀) (μ : ℕ) (j : Fin μ) :
        b.padψ μ j ∈ U₁ := by
      rw [Border.padψ]
      split_ifs
      exacts [hb.1 _, U₁.zero_mem]
    congr 3
    ext l k
    simp only [Border.compMatrix, Matrix.of_apply]
    rcases k with j | i
    · simp only [Sum.elim_inl, key (add_comm _ _) h1.2.2 (sub_mem (hψ hf₁ _ j) (hψ hg₁ _ j))]
    · simp only [Sum.elim_inr, key (add_comm _ _) h1.2.2 U₁.zero_mem]
  · exact absurd ⟨hf, hg, h1.2.2⟩ h2
  · exact absurd ⟨hf₁, hg₁, h2.2.2⟩ h1
  · rfl

namespace WeakSpaces

variable {W : WeakSpaces U E F} {L : E →L[ℝ] F}

/-- **A border which frames a map on the smaller space** also does so on the larger one. -/
theorem Realises.isFraming_of_le (h : W.Realises D L) (hL : IsFredholm L) (hD : Gains U U₁ D)
    (hU : U₁ ≤ U) (hd : DenseRange fun u : U₁ => W.value ⟨u, hU u.2⟩)
    (hQ₀ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u) (hb : b.IsFraming D U₁ U₁ Q₀) :
    b.IsFraming D U U Q₀ := by
  have hQ : IsLinearMap ℝ fun u : U => b.Q u :=
    ⟨fun u v => funext fun k => (hQ₀ _ (hb.2.1 k)).map_add u v,
      fun c u => funext fun k => (hQ₀ _ (hb.2.1 k)).map_smul c u⟩
  refine ⟨fun j => hU (hb.1 j), hb.2.1, fun u hu v hv => hQ.map_add ⟨u, hu⟩ ⟨v, hv⟩,
    fun c u hu => hQ.map_smul c ⟨u, hu⟩, fun f hf y => ?_⟩
  have hlin := isLinearMap_extend (ψ := b.ψ) (M := b.M) h.isLinearMap hQ
  -- the right-hand side lies in the smaller space up to a value of the map
  obtain ⟨v, f₁, hv⟩ : ∃ (v : U) (f₁ : U₁), D v = f - f₁ := by
    have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
    have : IsClosed (L.range : Set F) := hL.isClosed_range
    let π : U₁ →ₗ[ℝ] F ⧸ L.range := L.range.mkQ ∘ₗ W.value ∘ₗ Submodule.inclusion hU
    have h1 : DenseRange π := (Submodule.Quotient.mk_surjective L.range).denseRange.comp hd
      continuous_quot_mk
    have h2 : LinearMap.range π = ⊤ := eq_top_iff.2 fun z _ =>
      ((LinearMap.range π).closed_of_finiteDimensional.closure_subset_iff.2 le_rfl)
        (by simpa [LinearMap.coe_range] using h1 z)
    obtain ⟨f₁, hf₁⟩ := LinearMap.range_eq_top.1 h2 (L.range.mkQ (W.value ⟨f, hf⟩))
    obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hf₁.symm
    obtain ⟨v, -, hv⟩ := h.exists_good x (⟨f, hf⟩ - Submodule.inclusion hU f₁) (by
      rw [map_sub]
      exact hx)
    exact ⟨v, f₁, hv⟩
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hb.2.2.2.2 f₁ f₁.2 (y - b.Q v)
  have h1 : extend D b.ψ b.Q b.M ((v + ⟨x.1, hU hx⟩ : U), x.2) = (f, y) := by
    have h2 := hlin.map_add (v, 0) (⟨x.1, hU hx⟩, x.2)
    rw [Prod.mk_add_mk, zero_add] at h2
    refine h2.trans ?_
    have h3 : extend D b.ψ b.Q b.M ((v : X), 0) = (f - f₁, b.Q v) := by
      simp [extend, hv]
    dsimp only
    rw [h3, hx']
    simp
  refine ⟨_, ⟨(v + ⟨x.1, hU hx⟩ : U).2, h1⟩, fun z hz => ?_⟩
  -- two solutions differ by a solution in the smaller space
  set a : U := v + ⟨x.1, hU hx⟩
  have h2 : extend D b.ψ b.Q b.M ((⟨z.1, hz.1⟩ - a : U), z.2 - x.2) = 0 :=
    (hlin.map_sub (⟨z.1, hz.1⟩, z.2) (a, x.2)).trans (sub_eq_zero.2 (hz.2.trans h1.symm))
  have h3 : ((⟨z.1, hz.1⟩ - a : U) : X) ∈ U₁ := by
    refine hD _ (⟨z.1, hz.1⟩ - a : U).2 ?_
    rw [eq_neg_of_add_eq_zero_left (congrArg Prod.fst h2)]
    exact neg_mem (sum_mem fun j _ => U₁.smul_mem _ (hb.1 j))
  obtain ⟨h4, h5⟩ := Prod.mk_inj.1 ((hb.2.2.2.2 0 U₁.zero_mem 0).unique (y₂ := (0, 0)) ⟨h3, h2⟩
    ⟨U₁.zero_mem, hlin.map_zero⟩)
  exact Prod.ext (sub_eq_zero.1 h4) (sub_eq_zero.1 h5)

/-- **Transport on the smaller space** gives the same sign on the larger one. -/
theorem RealisesFamily.transportSign_of_le [CompleteSpace E] [CompleteSpace F] {D : ℝ → X → X}
    {L : ℝ → E →L[ℝ] F} {s : ℤ} (h : W.RealisesFamily Q₀ (Icc 0 1) D L)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, Gains U U₁ (D t)) (hU : U₁ ≤ U)
    (hd : DenseRange fun u : U₁ => W.value ⟨u, hU u.2⟩) (hf : f.IsFraming (D 0) U₁ U₁ Q₀)
    (hg : g.IsFraming (D 1) U₁ U₁ Q₀) (hs : TransportSign D U₁ U₁ Q₀ f g s) :
    TransportSign D U U Q₀ f g s := by
  obtain ⟨-, N, r, c, h0, h1, hm, hc, -, hs⟩ := hs
  have hr := SingularInstanton.mem_Icc_of_subdivision h0 h1 hm
  have hle {b : Border X X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hb : b.IsFraming (D t) U₁ U₁ Q₀) :
      b.IsFraming (D t) U U Q₀ :=
    (h.realises t ht).isFraming_of_le (h.isFredholm t ht) (hD t ht) hU hd h.isLinearMap_form hb
  have hi (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (hr i.castSucc).1 (hr i.succ).2
  refine ⟨fun t ht => ⟨⟨U, rfl, (h.realises t ht).isLinearMap⟩, U, rfl⟩, N, r, c, h0, h1, hm,
    fun i t ht => hle (hi i ht) (hc i t ht), fun i w hw y => ?_, ?_⟩
  · have h2 {t : ℝ} (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :=
      h.exists_isContinuousFraming (hi i ht) (hle (hi i ht) (hc i t ht))
    refine ⟨fun t ht => ?_, fun q hq t ht => ?_⟩ <;> obtain ⟨J, hJ, -, h3, -⟩ := h2 ht
    · exact ((h3.2 w hw y).1 t (mem_of_mem_nhdsWithin (hi i ht) hJ)).mono_of_mem_nhdsWithin
        (nhdsWithin_mono t (hi i) hJ)
    · exact ((h3.2 w hw y).2 q hq t (mem_of_mem_nhdsWithin (hi i ht) hJ)).mono_of_mem_nhdsWithin
        (nhdsWithin_mono t (hi i) hJ)
  · have key {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b b' : Border X X} (hb : b.IsFraming (D t) U₁ U₁ Q₀)
        (hb' : b'.IsFraming (D t) U₁ U₁ Q₀) :
        relSign (D t) U U Q₀ b b' = relSign (D t) U₁ U₁ Q₀ b b' :=
      (relSign_eq_of_le hU (hle ht hb) (hle ht hb') hb hb').symm
    have hleft (i : Fin (N + 1)) : r i.castSucc ∈ Icc (r i.castSucc) (r i.succ) :=
      left_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
    have hright (i : Fin (N + 1)) : r i.succ ∈ Icc (r i.castSucc) (r i.succ) :=
      right_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
    rw [key ⟨le_rfl, zero_le_one⟩ hf (hc 0 0 (h0 ▸ hleft 0)),
      key ⟨zero_le_one, le_rfl⟩ (hc (.last N) 1 (h1 ▸ hright (.last N))) hg,
      Finset.prod_congr rfl fun i _ => key (hr _) (hc i.castSucc _ (i.succ_castSucc ▸ hright _))
        (hc i.succ _ (hleft _)), hs]

end WeakSpaces

end FurtherProofs.InstantonKnot
