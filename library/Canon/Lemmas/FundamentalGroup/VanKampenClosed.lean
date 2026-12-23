/-
The theorem of Seifert and van Kampen for two closed sets that are locally cones.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Port.Topology.InjectiveUnion
import Mathlib.Tactic.Group
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The Seifert-van Kampen theorem for two closed sets

Let two closed path connected sets cover a space with small simply connected neighbourhoods and
meet in a path connected set.  If every common point has small open neighbourhoods that meet each
of the sets in a simply connected set and their intersection in a path connected one, as a point
of a locally flat two-sided hypersurface has, homomorphisms of the groups of the two sets that
agree on the group of their intersection extend to the group of the space.  No collar of the
intersection is needed.

## Main results

* `VanKampen.exists_extension_of_isClosed_union`: the cocycle form.
* `FundamentalGroup.exists_monoidHom_of_isClosed_union`: the group form.
-/

open Set Filter Topology MulOpposite
open scoped unitInterval

noncomputable section

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {A B : Set X}
  {Φ : ∀ a b : X, Path a b → H}

/-- The neighbourhood `N` of `x` meets the set `S` only when `x` lies in it, and then in a simply
connected set. -/
def IsConeAt (N S : Set X) (x : X) : Prop :=
  (N ∩ S).Nonempty → x ∈ S ∧ SimplyConnectedSpace ↥(N ∩ S)

/-- A cocycle on a set has one value on two paths in a simply connected part of the set with the
same ends. -/
theorem IsCocycleOn.eq_of_simplyConnected {N S : Set X} (h : IsCocycleOn S Φ)
    [SimplyConnectedSpace ↥(N ∩ S)] {a b : X} {p q : Path a b} (hp : ∀ t, p t ∈ N ∩ S)
    (hq : ∀ t, q t ∈ N ∩ S) : Φ _ _ p = Φ _ _ q :=
  h.2 p q (fun t => (hp t).2) (fun t => (hq t).2) (Path.Homotopic.of_forall_eq (fun _ => rfl)
    (fun _ => rfl) ((SimplyConnectedSpace.paths_homotopic (p.subtypeMk hp) (q.subtypeMk hq)).map
      ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩))

/-- **Gauge of a cone neighbourhood.** On a neighbourhood that meets both sets in cones about its
centre a cocycle on the two sets is the change of a function of the points. -/
theorem exists_gauge (hcA : IsCocycleOn A Φ) (hcB : IsCocycleOn B Φ)
    {N : Set X} {x : X} (hxN : x ∈ N) (hA : IsConeAt N A x) (hB : IsConeAt N B x)
    (hI : (N ∩ (A ∩ B)).Nonempty → x ∈ A ∩ B ∧ IsPathConnected (N ∩ (A ∩ B))) :
    ∃ g : X → H, ∀ S, (S = A ∨ S = B) → ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ N ∩ S) →
      g b = g a * Φ _ _ p := by
  classical
  have hjoin : ∀ S, IsConeAt N S x → ∀ y ∈ N ∩ S, ∃ p : Path x y, ∀ t, p t ∈ N ∩ S := by
    intro S hS y hy
    obtain ⟨hxS, hsc⟩ := hS ⟨y, hy⟩
    have hj := (isPathConnected_iff_pathConnectedSpace.2
      (inferInstance : PathConnectedSpace ↥(N ∩ S))).joinedIn x ⟨hxN, hxS⟩ y hy
    exact ⟨hj.somePath, hj.somePath_mem⟩
  choose pA hpA using hjoin A hA
  choose pB hpB using hjoin B hB
  let g : X → H := fun y => if hy : y ∈ N ∩ A then Φ _ _ (pA y hy)
    else if hy' : y ∈ N ∩ B then Φ _ _ (pB y hy') else 1
  have hgA : ∀ y (hy : y ∈ N ∩ A) (p : Path x y), (∀ t, p t ∈ N ∩ A) → g y = Φ _ _ p := by
    intro y hy p hp
    have := (hA ⟨y, hy⟩).2
    exact (dif_pos hy).trans (hcA.eq_of_simplyConnected (hpA y hy) hp)
  have hgB : ∀ y (hy : y ∈ N ∩ B) (p : Path x y), (∀ t, p t ∈ N ∩ B) → g y = Φ _ _ p := by
    intro y hy p hp
    have := (hB ⟨y, hy⟩).2
    by_cases hyA : y ∈ N ∩ A
    · obtain ⟨hx, hpc⟩ := hI ⟨y, hy.1, hyA.2, hy.2⟩
      have hj := hpc.joinedIn x ⟨hxN, hx⟩ y ⟨hy.1, hyA.2, hy.2⟩
      rw [hgA y hyA hj.somePath fun t => ⟨(hj.somePath_mem t).1, (hj.somePath_mem t).2.1⟩]
      exact hcB.eq_of_simplyConnected (fun t => ⟨(hj.somePath_mem t).1, (hj.somePath_mem t).2.2⟩) hp
    · exact (dif_neg hyA).trans ((dif_pos hy).trans (hcB.eq_of_simplyConnected (hpB y hy) hp))
  refine ⟨g, ?_⟩
  rintro S (rfl | rfl) a b p hp
  · have ha : a ∈ N ∩ S := p.source ▸ hp 0
    rw [hgA a ha _ (hpA a ha), hgA b (p.target ▸ hp 1) ((pA a ha).trans p)
      (Path.trans_mem (hpA a ha) hp), hcA.1 _ _ (fun t => (hpA a ha t).2) fun t => (hp t).2]
  · have ha : a ∈ N ∩ S := p.source ▸ hp 0
    rw [hgB a ha _ (hpB a ha), hgB b (p.target ▸ hp 1) ((pB a ha).trans p)
      (Path.trans_mem (hpB a ha) hp), hcB.1 _ _ (fun t => (hpB a ha t).2) fun t => (hp t).2]

/-- **Cocycle form.** A cocycle on two closed sets that are locally cones and cover a space
extends to a multiplicative and homotopy invariant value of all paths. -/
theorem exists_extension_of_isClosed_union (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ)
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hmeet : ∀ x ∈ A ∩ B, ∀ O ∈ 𝓝 x, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      SimplyConnectedSpace ↥(N ∩ A) ∧ SimplyConnectedSpace ↥(N ∩ B) ∧
      IsPathConnected (N ∩ (A ∩ B)))
    (hcA : IsCocycleOn A Φ) (hcB : IsCocycleOn B Φ) :
    ∃ Ψ : ∀ {a b : X}, Path.Homotopic.Quotient a b → H,
      (∀ {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c),
        Ψ (p.trans q) = Ψ p * Ψ q) ∧
      ∀ S, (S = A ∨ S = B) → ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ S) →
        Ψ (Path.Homotopic.Quotient.mk p) = Φ _ _ p := by
  -- small neighbourhoods that are cones for both sets
  have hgood : ∀ x, ∀ O ∈ 𝓝 x, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ IsConeAt N A x ∧
      IsConeAt N B x ∧ ((N ∩ (A ∩ B)).Nonempty → x ∈ A ∩ B ∧ IsPathConnected (N ∩ (A ∩ B))) := by
    intro x O hO
    by_cases hx : x ∈ A ∩ B
    · obtain ⟨N, hN, hxN, hNO, h₁, h₂, h₃⟩ := hmeet x hx O hO
      exact ⟨N, hN, hxN, hNO, fun _ => ⟨hx.1, h₁⟩, fun _ => ⟨hx.2, h₂⟩, fun _ => ⟨hx, h₃⟩⟩
    · have hcov : x ∈ A ∪ B := hAB ▸ mem_univ x
      have key : ∀ S T : Set X, IsClosed T → S ∪ T = univ → x ∈ S → x ∉ T →
          ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ IsConeAt N S x ∧ N ∩ T = ∅ := by
        intro S T hT hST hxS hxT
        obtain ⟨N, hN, hxN, hNO, hsc⟩ := hnice x (O ∩ Tᶜ)
          (inter_mem hO (hT.isOpen_compl.mem_nhds hxT))
        have hNS : N ∩ S = N := inter_eq_left.2 fun y hy =>
          ((hST ▸ mem_univ y : y ∈ S ∪ T)).resolve_right (hNO hy).2
        refine ⟨N, hN, hxN, fun y hy => (hNO hy).1, fun _ => ⟨hxS, ?_⟩,
          eq_empty_iff_forall_notMem.2 fun y hy => (hNO hy.1).2 hy.2⟩
        rw [hNS]
        exact hsc
      by_cases hxA : x ∈ A
      · obtain ⟨N, hN, hxN, hNO, hc, he⟩ := key A B hB hAB hxA fun h => hx ⟨hxA, h⟩
        exact ⟨N, hN, hxN, hNO, hc, fun h => absurd he h.ne_empty,
          fun ⟨y, hy⟩ => absurd he (Nonempty.ne_empty ⟨y, hy.1, hy.2.2⟩)⟩
      · obtain ⟨N, hN, hxN, hNO, hc, he⟩ :=
          key B A hA (union_comm A B ▸ hAB) (hcov.resolve_left hxA) hxA
        exact ⟨N, hN, hxN, hNO, fun h => absurd he h.ne_empty, hc,
          fun ⟨y, hy⟩ => absurd he (Nonempty.ne_empty ⟨y, hy.1, hy.2.1⟩)⟩
  -- a gauge on each of them
  choose N hN hxN _ hcoA hcoB hcoI using fun x => hgood x univ univ_mem
  choose g hg using fun x => exists_gauge hcA hcB (hxN x) (hcoA x) (hcoB x) (hcoI x)
  let θ : ∀ k ⦃a b : N k⦄, Path.Homotopic.Quotient a b → H :=
    fun k a b _ => (g k a)⁻¹ * g k b
  -- two gauges differ by a locally constant function
  have hconst : ∀ k l, ∀ y ∈ N k ∩ N l, ∀ᶠ z in 𝓝 y,
      g k z * (g l z)⁻¹ = g k y * (g l y)⁻¹ := by
    intro k l y hy
    obtain ⟨N', hN', hyN', hsub, hA', hB', -⟩ :=
      hgood y (N k ∩ N l) (((hN k).inter (hN l)).mem_nhds hy)
    filter_upwards [hN'.mem_nhds hyN'] with z hz
    obtain ⟨S, hS, hzS, hcone⟩ : ∃ S, (S = A ∨ S = B) ∧ z ∈ S ∧ IsConeAt N' S y := by
      rcases (hAB ▸ mem_univ z : z ∈ A ∪ B) with h | h
      exacts [⟨A, .inl rfl, h, hA'⟩, ⟨B, .inr rfl, h, hB'⟩]
    obtain ⟨hyS, hsc⟩ := hcone ⟨z, hz, hzS⟩
    have hj := (isPathConnected_iff_pathConnectedSpace.2
      (inferInstance : PathConnectedSpace ↥(N' ∩ S))).joinedIn y ⟨hyN', hyS⟩ z ⟨hz, hzS⟩
    rw [hg k S hS hj.somePath fun t => ⟨(hsub (hj.somePath_mem t).1).1, (hj.somePath_mem t).2⟩,
      hg l S hS hj.somePath fun t => ⟨(hsub (hj.somePath_mem t).1).2, (hj.somePath_mem t).2⟩]
    group
  obtain ⟨Ψ, hΨ, hΨext⟩ := Port.exists_extension_of_transports hN (fun x => ⟨x, hxN x⟩) hnice θ
    (fun k a b c _ _ => by simp only [θ]; group) fun k l a b a' b' γ δ hγδ => by
      have ha : (a : X) = a' := by simpa using hγδ 0
      have hb : (b : X) = b' := by simpa using hγδ 1
      have hloc : IsLocallyConstant fun t : I => g k (γ t) * (g l (γ t))⁻¹ :=
        IsLocallyConstant.iff_eventually_eq _ |>.2 fun t =>
          (continuous_subtype_val.comp γ.continuous).continuousAt.eventually
            (hconst k l (γ t) ⟨(γ t).2, (hγδ t).symm ▸ (δ t).2⟩)
      have h := hloc.apply_eq_of_preconnectedSpace 0 1
      simp only [Path.source, Path.target] at h
      show (g k a)⁻¹ * g k b = (g l a')⁻¹ * g l b'
      rw [← ha, ← hb]
      rw [show g k b = g k a * (g l a)⁻¹ * g l b by rw [h]; group]
      group
  refine ⟨Ψ, hΨ, fun S hS a b p hp => ?_⟩
  have hcS : IsCocycleOn S Φ := hS.elim (fun h => h ▸ hcA) fun h => h ▸ hcB
  -- along a path in one of the sets the two values grow alike
  let F : I → H := fun t => Ψ (Path.Homotopic.Quotient.mk (p.subpath 0 t)) *
    (Φ _ _ (p.subpath 0 t))⁻¹
  have hmem : ∀ s t u, p.subpath s t u ∈ S := fun s t u => by
    obtain ⟨v, -, e⟩ : p.subpath s t u ∈ p '' uIcc s t := p.range_subpath s t ▸ mem_range_self u
    exact e ▸ hp v
  have hloc : IsLocallyConstant F := IsLocallyConstant.iff_eventually_eq _ |>.2 fun s => by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (p.continuous.continuousAt.preimage_mem_nhds ((hN (p s)).mem_nhds (hxN (p s))))
    filter_upwards [Metric.ball_mem_nhds s hr] with t ht
    have hN' : ∀ u, p.subpath s t u ∈ N (p s) := fun u => by
      obtain ⟨v, hv, e⟩ : p.subpath s t u ∈ p '' uIcc s t :=
        p.range_subpath s t ▸ mem_range_self u
      rw [← e]
      refine hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 ht)))
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc (show (v : ℝ) ∈ uIcc (s : ℝ) t by
        rcases le_total s t with hst | hst
        · rw [uIcc_of_le hst] at hv
          rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)]
          exact hv
        · rw [uIcc_of_ge hst] at hv
          rw [uIcc_of_ge (show (t : ℝ) ≤ s from hst)]
          exact hv)
    have hval : Ψ (Path.Homotopic.Quotient.mk (p.subpath s t)) = Φ _ _ (p.subpath s t) := by
      refine (hΨext (p s) _ _ ((p.subpath s t).subtypeMk hN')).trans ?_
      show (g _ (p s))⁻¹ * g _ (p t) = _
      rw [hg _ S hS (p.subpath s t) fun u => ⟨hN' u, hmem s t u⟩, inv_mul_cancel_left]
    let p' := p.subtypeMk hp
    have h1 : Ψ (Path.Homotopic.Quotient.mk (p.subpath 0 t)) =
        Ψ (Path.Homotopic.Quotient.mk (p.subpath 0 s)) *
          Ψ (Path.Homotopic.Quotient.mk (p.subpath s t)) := by
      rw [← hΨ, ← Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath p 0 s t⟩]
    have h2 : Φ _ _ (p.subpath 0 t) = Φ _ _ (p.subpath 0 s) * Φ _ _ (p.subpath s t) := by
      rw [← hcS.1 _ _ (hmem 0 s) (hmem s t)]
      refine hcS.2 _ _ (hmem 0 t) (Path.trans_mem (hmem 0 s) (hmem s t)) ?_
      refine Path.Homotopic.of_forall_eq (p' := p'.subpath 0 t)
        (q' := (p'.subpath 0 s).trans (p'.subpath s t)) (fun u => Subtype.ext rfl) (fun u => ?_)
        ⟨(Path.Homotopy.subpathTransSubpath p' 0 s t).symm⟩
      refine Subtype.ext ?_
      show (p.subpath 0 s).trans (p.subpath s t) u = ((p'.subpath 0 s).trans (p'.subpath s t) u : X)
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    simp only [F, h1, h2, hval]
    group
  have h := hloc.apply_eq_of_preconnectedSpace 0 1
  have h0 : F 0 = 1 := by
    have ha : Ψ (Path.Homotopic.Quotient.refl (p 0)) = 1 := by
      have e := hΨ (Path.Homotopic.Quotient.refl (p 0)) (Path.Homotopic.Quotient.refl (p 0))
      rwa [Path.Homotopic.Quotient.refl_trans, left_eq_mul] at e
    simp only [F, Path.subpath_self, Path.Homotopic.Quotient.mk_refl, ha,
      hcS.refl (hp 0), inv_one, mul_one]
  rw [h0] at h
  have e : ∀ Θ : ∀ a b : X, Path a b → H, Θ _ _ (p.subpath 0 1) = Θ _ _ p := fun Θ =>
    congr_of_forall_eq Θ _ _ fun u => by
      show p (Icc.convexComb 0 1 u) = p u
      rw [Icc.convexComb_zero_one]
  simp only [F] at h
  have h' := eq_of_mul_inv_eq_one h.symm
  rwa [e Φ, e (fun _ _ q => Ψ (Path.Homotopic.Quotient.mk q))] at h'

end VanKampen

namespace FundamentalGroup

open VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {A B : Set X} {x₀ : X}

/-- **The Seifert-van Kampen theorem for two closed sets.** Homomorphisms of the groups of two
closed path connected sets that cover the space, are locally cones and meet in a path connected
set extend to the group of the space when they agree on the group of the intersection. -/
theorem exists_monoidHom_of_isClosed_union (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (hAc : IsPathConnected A) (hBc : IsPathConnected B)
    (hABc : IsPathConnected (A ∩ B))
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hmeet : ∀ x ∈ A ∩ B, ∀ O ∈ 𝓝 x, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧
      SimplyConnectedSpace ↥(N ∩ A) ∧ SimplyConnectedSpace ↥(N ∩ B) ∧
      IsPathConnected (N ∩ (A ∩ B)))
    (hx₀A : x₀ ∈ A) (hx₀B : x₀ ∈ B) (f : FundamentalGroup A ⟨x₀, hx₀A⟩ →* H)
    (g : FundamentalGroup B ⟨x₀, hx₀B⟩ →* H)
    (hfg : ∀ c : FundamentalGroup ↥(A ∩ B) ⟨x₀, hx₀A, hx₀B⟩,
      f (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ c) =
        g (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ c)) :
    ∃ h : FundamentalGroup X x₀ →* H,
      h.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀A⟩) = f ∧
        h.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀B⟩) = g := by
  obtain ⟨η, hηA, hηB, hη₀⟩ := exists_connecting_paths hAB hAc hBc hABc hx₀A hx₀B
  have hfg' : ∀ (l : Path x₀ x₀) (hlA : ∀ t, l t ∈ A) (hlB : ∀ t, l t ∈ B),
      f (loopClass hx₀A l hlA) = g (loopClass hx₀B l hlB) := fun l hlA hlB =>
    hfg (loopClass (s := A ∩ B) ⟨hx₀A, hx₀B⟩ l fun t => ⟨hlA t, hlB t⟩)
  obtain ⟨Ψ, hΨ, hΨext⟩ := exists_extension_of_isClosed_union hA hB hAB hnice hmeet
    (Φ := glue η hηA hηB f g) isCocycleOn_glue_left (isCocycleOn_glue_right hfg')
  refine ⟨MonoidHom.mk' (fun c => (Ψ c.toPath).unop) fun c c' => ?_, ?_, ?_⟩
  · show (Ψ (c'.toPath.trans c.toPath)).unop = _
    rw [hΨ, unop_mul]
  · refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with | _ l =>
    change (Ψ (Path.Homotopic.Quotient.mk (l.map continuous_subtype_val))).unop = _
    rw [hΨext A (.inl rfl) _ fun t => (l t).2, glue_of_left _ fun t => (l t).2, unop_op]
    exact congrArg f
      (loopClass_conjLoop_of_refl hx₀A hηA hη₀ (l.map continuous_subtype_val) fun t => (l t).2)
  · refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with | _ l =>
    change (Ψ (Path.Homotopic.Quotient.mk (l.map continuous_subtype_val))).unop = _
    rw [hΨext B (.inr rfl) _ fun t => (l t).2, glue_of_right hfg' _ fun t => (l t).2, unop_op]
    exact congrArg g
      (loopClass_conjLoop_of_refl hx₀B hηB hη₀ (l.map continuous_subtype_val) fun t => (l t).2)

end FundamentalGroup

end
