/-
Chains of surfaces of a knot that meet only in the knot, leading to a level of a changed map.
-/
import Canon.Lemmas.Analysis.CircleValuedSard
import Canon.Lemmas.Knot.Signature.RegularLevel

/-!
# Chains of disjoint surfaces

Let `ψ` be a circle-valued map off a knot `K` whose levels near `c₀` are oriented surfaces of `K`
(pages), and `g` a smooth function with compact support off `K`.  Going from `ψ` to `ψ + g` in
`N` steps `ψ + (k / N) g`, with levels alternately above and below `c₀`, gives a chain of
oriented surfaces of `K` in which neighbours meet only in `K`, from the page at `c₀` to a surface
in a level of `ψ + g` as near to `c₀` as wanted.

## Main results

* `Knot.exists_surface_chain`: the chain.
* `Knot.exists_surface_chain_disjoint`: a chain to a surface that misses a compact set that
  `ψ + g` does not send to `c₀`.
-/

open scoped Manifold ContDiff Topology
open Set Filter AddCircle

namespace Knot

/-- A circle-valued map with smooth lifts keeps them after adding a smooth real function. -/
theorem hasSmoothLiftsOn_add_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
    {ψ : E → AddCircle p} {s : Set E} (hψ : HasSmoothLiftsOn ψ s) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) : HasSmoothLiftsOn (fun x => ψ x + (g x : AddCircle p)) s := by
  intro x hx
  obtain ⟨U, hU, hxU, f, hf, hfψ⟩ := hψ x hx
  exact ⟨U, hU, hxU, fun y => f y + g y, hf.add hg.contDiffOn,
    fun y hy => by rw [AddCircle.coe_add, hfψ y hy]⟩

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- One level of a changed map: in every non-empty interval inside the range of the pages there
is a value `a` such that some oriented surface of `K` lies in the union of `K` with the level
`c₀ + a` of `ψ + t g`. -/
theorem exists_surface_in_level {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ K.carrierᶜ) {η c₀ : ℝ}
    (hpages : ∀ a : ℝ, |a| < η → ∃ P N, IsSeifertMatrix.IsOrientedSurface K P N ∧
      (∀ x, x ∉ K.carrier → (x ∈ P ↔ ψ x = ((c₀ + a : ℝ) : AddCircle (4 * Real.pi)))) ∧
      ∀ x ∈ P, x ∉ K.carrier → ∀ (U : Set (EuclideanSpace ℝ (Fin 3)))
        (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
        (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = ψ y) → 0 < fderiv ℝ f x (N x))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgK : Disjoint (tsupport g) K.carrier) (t : ℝ) {lo hi : ℝ} (hlt : lo < hi)
    (hlo : -η < lo) (hhi : hi < η) :
    ∃ a ∈ Ioo lo hi, ∃ F ν, IsSeifertMatrix.IsOrientedSurface K F ν ∧
      ∀ x ∈ F, x ∈ K.carrier ∨
        ψ x + ((t * g x : ℝ) : AddCircle (4 * Real.pi)) = ((c₀ + a : ℝ) : AddCircle _) := by
  set H : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi) :=
    fun x => ψ x + ((t * g x : ℝ) : AddCircle (4 * Real.pi))
  have hH : HasSmoothLiftsOn H K.carrierᶜ :=
    hasSmoothLiftsOn_add_coe hψ (contDiff_const.mul hg)
  have hI : IsOpen ((fun a : ℝ => ((c₀ + a : ℝ) : AddCircle (4 * Real.pi))) '' Ioo lo hi) :=
    ((QuotientAddGroup.isOpenMap_coe).comp (Homeomorph.addLeft c₀).isOpenMap) _ isOpen_Ioo
  obtain ⟨c, ⟨a, ha, rfl⟩, hc⟩ := exists_mem_isRegularValueOn hH hI
    (nonempty_Ioo.2 hlt |>.image _)
  obtain ⟨P, N, hP, hPeq, hPpos⟩ := hpages a (abs_lt.2 ⟨hlo.trans ha.1, ha.2.trans hhi⟩)
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (tsupport g)ᶜ
  have hHW : ∀ x ∈ W, H x = ψ x := fun x hx => by
    simp [H, image_eq_zero_of_notMem_tsupport hx]
  have hb : Bornology.IsBounded {x | x ∉ K.carrier ∧
      H x = ((c₀ + a : ℝ) : AddCircle (4 * Real.pi))} := by
    obtain ⟨⟨gP, hgP⟩, -⟩ := hP
    have hPc : IsCompact P := isCompact_iff_compactSpace.2 (Surface.IsOfType.compactSpace hgP)
    refine (hgc.isCompact.isBounded.union hPc.isBounded).subset fun x hx => ?_
    by_cases hxW : x ∈ W
    · exact Or.inr ((hPeq x hx.1).2 (hHW x hxW ▸ hx.2))
    · exact Or.inl (not_not.1 hxW)
  refine ⟨a, ha, exists_isOrientedSurface_of_level hH hc hb hP (W := W)
    (isClosed_tsupport g).isOpen_compl (fun x hx hxg => hgK.le_bot ⟨hxg, hx⟩)
    (fun x hxW hxK => by rw [hHW x hxW]; exact hPeq x hxK) ?_⟩
  intro x hxW hxP hxK U f hU hxU hf hfH
  exact hPpos x hxP hxK (U ∩ W) f (hU.inter (isClosed_tsupport g).isOpen_compl) ⟨hxU, hxW⟩
    (hf.mono inter_subset_left) fun y hy => by rw [hfH y hy.1, hHW y hy.2]

/-- **The chain.**  Let `F` be an oriented surface of `K` that is, off `K`, the level `c₀` of
`ψ`, let the levels within `η` of `c₀` be pages, and let `g` be smooth with compact support off
`K`.  For every `δ > 0` there is an oriented surface `F'` of `K` in a level of `ψ + g` within `δ`
of `c₀`, joined to `F` by a chain of oriented surfaces of `K` whose neighbours meet only
in `K`. -/
theorem exists_surface_chain {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ K.carrierᶜ) {η c₀ : ℝ} (hη : 0 < η)
    (hpages : ∀ a : ℝ, |a| < η → ∃ P N, IsSeifertMatrix.IsOrientedSurface K P N ∧
      (∀ x, x ∉ K.carrier → (x ∈ P ↔ ψ x = ((c₀ + a : ℝ) : AddCircle (4 * Real.pi)))) ∧
      ∀ x ∈ P, x ∉ K.carrier → ∀ (U : Set (EuclideanSpace ℝ (Fin 3)))
        (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
        (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = ψ y) → 0 < fderiv ℝ f x (N x))
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface K F ν)
    (hFψ : ∀ x ∈ F, x ∈ K.carrier ∨ ψ x = (c₀ : AddCircle (4 * Real.pi)))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgK : Disjoint (tsupport g) K.carrier) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, |a| < δ ∧ ∃ F' ν', IsSeifertMatrix.IsOrientedSurface K F' ν' ∧
      (∀ x ∈ F', x ∈ K.carrier ∨
        ψ x + (g x : AddCircle (4 * Real.pi)) = ((c₀ + a : ℝ) : AddCircle (4 * Real.pi))) ∧
      Relation.ReflTransGen (fun A B => (∃ μ, IsSeifertMatrix.IsOrientedSurface K A μ) ∧
        (∃ μ, IsSeifertMatrix.IsOrientedSurface K B μ) ∧ A ∩ B = K.carrier) F F' := by
  -- a window `e` and a number of steps `n + 2` with `M / (n + 2) < e`
  set e : ℝ := min η 1 / 4 with he
  have hmin : (0 : ℝ) < min η 1 := lt_min hη one_pos
  have he0 : 0 < e := by positivity
  have he4 : 4 * e ≤ η := by
    rw [he]
    linarith [min_le_left η 1]
  have he1 : 4 * e ≤ 1 := by
    rw [he]
    linarith [min_le_right η 1]
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  obtain ⟨n, hn⟩ := exists_nat_gt (M / e)
  set Ns : ℝ := (n : ℝ) + 2 with hNs
  have hNs0 : 0 < Ns := by positivity
  have hgN : ∀ x, |g x / Ns| < e := by
    intro x
    have h1 : |g x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
    rw [abs_div, abs_of_pos hNs0, div_lt_iff₀ hNs0]
    rw [div_lt_iff₀ he0] at hn
    nlinarith [he0]
  -- two neighbours of the chain meet only in the knot
  have hmeet : ∀ (k : ℝ) (A B : Set (EuclideanSpace ℝ (Fin 3))) (a b : ℝ)
      (μ₁ μ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertMatrix.IsOrientedSurface K A μ₁ → IsSeifertMatrix.IsOrientedSurface K B μ₂ →
      (∀ x ∈ A, x ∈ K.carrier ∨ ψ x + ((k / Ns * g x : ℝ) : AddCircle (4 * Real.pi)) =
        ((c₀ + a : ℝ) : AddCircle (4 * Real.pi))) →
      (∀ x ∈ B, x ∈ K.carrier ∨ ψ x + (((k + 1) / Ns * g x : ℝ) : AddCircle (4 * Real.pi)) =
        ((c₀ + b : ℝ) : AddCircle (4 * Real.pi))) →
      e ≤ |b - a| → |b - a| ≤ 2 → A ∩ B = K.carrier := by
    intro k A B a b μ₁ μ₂ hA hB hAl hBl hab hab2
    refine Subset.antisymm (fun x hx => ?_) fun x hx =>
      ⟨(hA.2.2.1 x hx).mem hx, (hB.2.2.1 x hx).mem hx⟩
    by_contra hxK
    have h1 := (hAl x hx.1).resolve_left hxK
    have h2 := (hBl x hx.2).resolve_left hxK
    have h3 : ((g x / Ns : ℝ) : AddCircle (4 * Real.pi)) = ((b - a : ℝ) : AddCircle _) := by
      have e1 : (g x / Ns : ℝ) = (k + 1) / Ns * g x - k / Ns * g x := by ring
      have e2 : (b - a : ℝ) = (c₀ + b) - (c₀ + a) := by ring
      rw [e1, e2, AddCircle.coe_sub, AddCircle.coe_sub, ← h1, ← h2]
      abel
    have h4 := hgN x
    have h5 : g x / Ns = b - a := by
      refine eq_of_coe_eq_of_abs_sub_lt h3 ?_
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
      have := abs_sub (g x / Ns) (b - a)
      linarith [Real.pi_gt_three]
    rw [h5] at h4
    linarith
  -- the intermediate surfaces: level above `c₀` at odd steps and below at even steps
  have hmid : ∀ k : ℕ, 1 ≤ k → ∃ a : ℝ,
      ((k % 2 = 1 → a ∈ Ioo (2 * e) (3 * e)) ∧ (k % 2 = 0 → a ∈ Ioo (-(3 * e)) (-(2 * e)))) ∧
      ∃ A μ, IsSeifertMatrix.IsOrientedSurface K A μ ∧
        (∀ x ∈ A, x ∈ K.carrier ∨ ψ x + (((k : ℝ) / Ns * g x : ℝ) : AddCircle (4 * Real.pi)) =
          ((c₀ + a : ℝ) : AddCircle (4 * Real.pi))) ∧
        Relation.ReflTransGen (fun A B => (∃ μ, IsSeifertMatrix.IsOrientedSurface K A μ) ∧
          (∃ μ, IsSeifertMatrix.IsOrientedSurface K B μ) ∧ A ∩ B = K.carrier) F A := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨a, ha, A, μ, hA, hAl⟩ := exists_surface_in_level hψ hpages hg hgc hgK (1 / Ns)
        (lo := 2 * e) (hi := 3 * e) (by linarith) (by linarith) (by linarith)
      refine ⟨a, ⟨fun _ => ha, fun h => by omega⟩, A, μ, hA, by simpa using hAl,
        Relation.ReflTransGen.single ⟨⟨ν, hF⟩, ⟨μ, hA⟩, ?_⟩⟩
      refine hmeet 0 F A 0 a ν μ hF hA (fun x hx => ?_) (by simpa using hAl) ?_ ?_
      · rcases hFψ x hx with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · rw [sub_zero, abs_of_pos (by linarith [ha.1] : (0 : ℝ) < a)]
        linarith [ha.1]
      · rw [sub_zero, abs_of_pos (by linarith [ha.1] : (0 : ℝ) < a)]
        linarith [ha.2]
    | succ k hk ih =>
      obtain ⟨a, ⟨hodd, heven⟩, A, μ, hA, hAl, hR⟩ := ih
      rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
      · have ha := heven hk2
        obtain ⟨b, hb, B, μ', hB, hBl⟩ := exists_surface_in_level hψ hpages hg hgc hgK
          (((k + 1 : ℕ) : ℝ) / Ns) (lo := 2 * e) (hi := 3 * e) (by linarith) (by linarith)
          (by linarith)
        refine ⟨b, ⟨fun _ => hb, fun h => by omega⟩, B, μ', hB, hBl,
          hR.tail ⟨⟨μ, hA⟩, ⟨μ', hB⟩, hmeet k A B a b μ μ' hA hB hAl ?_ ?_ ?_⟩⟩
        · simpa using hBl
        · rw [abs_of_pos (by linarith [ha.2, hb.1] : (0 : ℝ) < b - a)]
          linarith [ha.2, hb.1]
        · rw [abs_of_pos (by linarith [ha.2, hb.1] : (0 : ℝ) < b - a)]
          linarith [ha.1, hb.2]
      · have ha := hodd hk2
        obtain ⟨b, hb, B, μ', hB, hBl⟩ := exists_surface_in_level hψ hpages hg hgc hgK
          (((k + 1 : ℕ) : ℝ) / Ns) (lo := -(3 * e)) (hi := -(2 * e)) (by linarith) (by linarith)
          (by linarith)
        refine ⟨b, ⟨fun h => by omega, fun _ => hb⟩, B, μ', hB, hBl,
          hR.tail ⟨⟨μ, hA⟩, ⟨μ', hB⟩, hmeet k A B a b μ μ' hA hB hAl ?_ ?_ ?_⟩⟩
        · simpa using hBl
        · rw [abs_of_neg (by linarith [hb.2, ha.1] : b - a < 0)]
          linarith [hb.2, ha.1]
        · rw [abs_of_neg (by linarith [hb.2, ha.1] : b - a < 0)]
          linarith [hb.1, ha.2]
  -- the last step
  obtain ⟨a, ⟨hodd, heven⟩, A, μ, hA, hAl, hR⟩ := hmid (n + 1) (by omega)
  obtain ⟨b, hb, B, μ', hB, hBl⟩ := exists_surface_in_level hψ hpages hg hgc hgK 1
    (lo := -(min δ e)) (hi := min δ e) (by linarith [lt_min hδ he0])
    (by linarith [min_le_right δ e]) (by linarith [min_le_right δ e])
  have habs : |b| < min δ e := abs_lt.2 hb
  refine ⟨b, habs.trans_le (min_le_left _ _), B, μ', hB, by simpa using hBl,
    hR.tail ⟨⟨μ, hA⟩, ⟨μ', hB⟩, hmeet ((n + 1 : ℕ) : ℝ) A B a b μ μ' hA hB hAl ?_ ?_ ?_⟩⟩
  · have h1 : (((n + 1 : ℕ) : ℝ) + 1) / Ns = 1 := by
      rw [div_eq_one_iff_eq hNs0.ne', hNs]
      push_cast
      ring
    rw [h1]
    simpa using hBl
  all_goals
    have hbe := abs_lt.1 (habs.trans_le (min_le_right δ e))
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
    · obtain ⟨h1, h2⟩ := heven h
      rw [abs_of_pos (by linarith : (0 : ℝ) < b - a)]
      linarith
    · obtain ⟨h1, h2⟩ := hodd h
      rw [abs_of_neg (by linarith : b - a < 0)]
      linarith

/-- **A chain to a surface that misses a compact set.**  In the situation of
`Knot.exists_surface_chain`, if a compact set off `K` has no point at which `ψ + g` takes the
value `c₀`, the chain may be chosen to end in a surface that misses this set. -/
theorem exists_surface_chain_disjoint {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ K.carrierᶜ) {η c₀ : ℝ} (hη : 0 < η)
    (hpages : ∀ a : ℝ, |a| < η → ∃ P N, IsSeifertMatrix.IsOrientedSurface K P N ∧
      (∀ x, x ∉ K.carrier → (x ∈ P ↔ ψ x = ((c₀ + a : ℝ) : AddCircle (4 * Real.pi)))) ∧
      ∀ x ∈ P, x ∉ K.carrier → ∀ (U : Set (EuclideanSpace ℝ (Fin 3)))
        (f : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen U → x ∈ U → ContDiffOn ℝ ∞ f U →
        (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = ψ y) → 0 < fderiv ℝ f x (N x))
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface K F ν)
    (hFψ : ∀ x ∈ F, x ∈ K.carrier ∨ ψ x = (c₀ : AddCircle (4 * Real.pi)))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgK : Disjoint (tsupport g) K.carrier) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (hCK : Disjoint C K.carrier)
    (hCc : ∀ x ∈ C, ψ x + (g x : AddCircle (4 * Real.pi)) ≠ (c₀ : AddCircle (4 * Real.pi))) :
    ∃ F' ν', IsSeifertMatrix.IsOrientedSurface K F' ν' ∧ Disjoint F' C ∧
      Relation.ReflTransGen (fun A B => (∃ μ, IsSeifertMatrix.IsOrientedSurface K A μ) ∧
        (∃ μ, IsSeifertMatrix.IsOrientedSurface K B μ) ∧ A ∩ B = K.carrier) F F' := by
  set φ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi) :=
    fun x => ψ x + (g x : AddCircle (4 * Real.pi))
  have hcont : ContinuousOn φ C := fun x hx =>
    ((hasSmoothLiftsOn_add_coe hψ hg).continuousAt
      (fun hxK => hCK.le_bot ⟨hx, hxK⟩)).continuousWithinAt
  have hopen : IsOpen ((fun a : ℝ => ((c₀ + a : ℝ) : AddCircle (4 * Real.pi))) ⁻¹' (φ '' C)ᶜ) :=
    (hC.image_of_continuousOn hcont).isClosed.isOpen_compl.preimage
      ((AddCircle.continuous_mk' _).comp (continuous_const.add continuous_id))
  have h0 : (0 : ℝ) ∈ (fun a : ℝ => ((c₀ + a : ℝ) : AddCircle (4 * Real.pi))) ⁻¹' (φ '' C)ᶜ := by
    rintro ⟨x, hx, hxc⟩
    exact hCc x hx (by simpa using hxc)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  obtain ⟨a, ha, F', ν', hF', hl, hR⟩ := exists_surface_chain hψ hη hpages hF hFψ hg hgc hgK hδ
  refine ⟨F', ν', hF', disjoint_left.2 fun x hxF hxC => ?_, hR⟩
  rcases hl x hxF with h | h
  · exact hCK.le_bot ⟨hxC, h⟩
  · exact hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]) ⟨x, hxC, h⟩

end Knot
