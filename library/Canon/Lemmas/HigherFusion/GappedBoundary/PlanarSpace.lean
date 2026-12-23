/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarFamily

/-!
# Convex spaces of planar bordisms

Functions on the plane together with cuts form a real vector space.  In a convex set of planar
bordisms any members are the vertices of a simplex of framed bordisms, compatibly with faces: they
are joined by straight paths, and these compose.

## Main definitions

* `HigherBord.ExtSimplex.mixWeight`: smooth weights on the extended simplex.
* `HigherFusion.PlanarSpace`: convex sets of planar bordisms.
* `HigherFusion.PlanarSpace.simplex`: the simplex with given vertices.
* `HigherFusion.PlanarSpace.edge`, `HigherFusion.PlanarSpace.triangle`: the straight path between
  two members, and the composition of straight paths.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace HigherBord.ExtSimplex

variable {l l' : ℕ}

/-- The denominator of the weights. -/
def mixSum (v : Fin (l + 1) → ℝ) : ℝ := ∑ j, expNegInvGlue (v j) + (∑ j, v j - 1) ^ 2

theorem mixSum_pos (v : Fin (l + 1) → ℝ) : 0 < mixSum v := by
  by_cases h : ∃ j, 0 < v j
  · obtain ⟨j, hj⟩ := h
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun i _ => expNegInvGlue.nonneg _)
      ⟨j, Finset.mem_univ j, expNegInvGlue.pos_of_pos hj⟩) (sq_nonneg _)
  · push Not at h
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => expNegInvGlue.nonneg _) ?_
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
    nlinarith

/-- Smooth weights on the extended simplex: the `i`-th vanishes where the `i`-th coordinate is not
positive. -/
def mixWeight (i : Fin (l + 1)) (v : Fin (l + 1) → ℝ) : ℝ := expNegInvGlue (v i) / mixSum v

theorem contDiff_mixWeight (i : Fin (l + 1)) : ContDiff ℝ ∞ (mixWeight i) := by
  refine ContDiff.div (expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ i)) ?_
    fun v => (mixSum_pos v).ne'
  exact (ContDiff.sum fun j _ => expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ j)).add
    (by fun_prop)

theorem mixWeight_nonneg (i : Fin (l + 1)) (v : Fin (l + 1) → ℝ) : 0 ≤ mixWeight i v :=
  div_nonneg (expNegInvGlue.nonneg _) (mixSum_pos v).le

theorem sum_mixWeight (s : ExtSimplex l) : ∑ i, mixWeight i s.1 = 1 := by
  simp only [mixWeight, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (mixSum_pos s.1).ne', mixSum, sum_eq_one]
  simp

/-- The weights on a face are those of its vertices. -/
theorem sum_mixWeight_pushforward {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : Fin (l' + 1) → Fin (l + 1)} (hf : Function.Injective f) (v : Fin (l' + 1) → ℝ)
    (c : Fin (l + 1) → V) :
    ∑ i, mixWeight i (pushforward f v) • c i = ∑ i, mixWeight i v • c (f i) := by
  have h1 : mixSum (pushforward f v) = mixSum v := by
    rw [mixSum, mixSum, sum_pushforward]
    refine congrArg (· + _) (Finset.sum_of_injOn f hf.injOn
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun i _ hi => ?_) fun i _ => ?_).symm
    · rw [pushforward_apply_of_forall_ne v fun a ha => hi ⟨a, by simp, ha⟩, expNegInvGlue.zero]
    · rw [pushforward_apply_of_injective hf]
  refine (Finset.sum_of_injOn f hf.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun i _ hi => ?_) fun i _ => ?_).symm
  · rw [mixWeight, pushforward_apply_of_forall_ne v fun a ha => hi ⟨a, by simp, ha⟩,
      expNegInvGlue.zero, zero_div, zero_smul]
  · rw [mixWeight, mixWeight, pushforward_apply_of_injective hf, h1]

end HigherBord.ExtSimplex

namespace HigherFusion

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- **Convex sets of planar bordisms**: cuts, given by their two ends, and a function `h` of
`(x, t₀)`.  For the members of the set the cuts are intervals in order, the graph `t₁ = h(x, t₀)` in
the box is uniformly bounded, over the cuts in the direction `0` the function depends on `x`, and
over those in the direction `1` it is not stationary. -/
structure PlanarSpace (k : Fin 3 → ℕ) where
  /-- The set. -/
  carrier : Set ((∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ))
  convex : Convex ℝ carrier
  lt : ∀ c ∈ carrier, ∀ i j, (c.1 i j).1 < (c.1 i j).2
  mono : ∀ c ∈ carrier, ∀ i, Monotone (c.1 i)
  contDiff : ∀ c ∈ carrier, ContDiff ℝ ∞ c.2
  bounded : ∃ R : ℝ, ∀ c ∈ carrier, ∀ x t, t ∈ Ioo (c.1 0 0).1 (c.1 0 (Fin.last _)).2 →
    c.2 (x, t) ∈ Ioo (c.1 1 0).1 (c.1 1 (Fin.last _)).2 → |x| ≤ R
  cut_zero : ∀ c ∈ carrier, ∀ j x t, t ∈ Ioo (c.1 0 0).1 (c.1 0 (Fin.last _)).2 →
    c.2 (x, t) ∈ Ioo (c.1 1 0).1 (c.1 1 (Fin.last _)).2 → t ∈ Icc (c.1 0 j).1 (c.1 0 j).2 →
      fderiv ℝ c.2 (x, t) (1, 0) ≠ 0
  cut_one : ∀ c ∈ carrier, ∀ j x t, t ∈ Ioo (c.1 0 0).1 (c.1 0 (Fin.last _)).2 →
    c.2 (x, t) ∈ Ioo (c.1 1 0).1 (c.1 1 (Fin.last _)).2 →
      c.2 (x, t) ∈ Icc (c.1 1 j).1 (c.1 1 j).2 → ∃ v, fderiv ℝ c.2 (x, t) v ≠ 0

namespace PlanarSpace

variable (S : PlanarSpace k)

/-- The member over a point of the extended simplex. -/
def mix (a : Fin (l + 1) → S.carrier) (s : ExtSimplex l) : S.carrier :=
  ⟨∑ i, ExtSimplex.mixWeight i s.1 • (a i).1, S.convex.sum_mem
    (fun i _ => ExtSimplex.mixWeight_nonneg i s.1) (ExtSimplex.sum_mixWeight s) fun i _ => (a i).2⟩

/-- The cuts over the extended simplex. -/
def cuts (a : Fin (l + 1) → S.carrier) (i : Fin 3) : IntSimplex (k i) l where
  a j s := ((S.mix a s).1.1 i j).1
  b j s := ((S.mix a s).1.1 i j).2
  smooth_a j := ⟨fun v => ∑ r, ExtSimplex.mixWeight r v * ((a r).1.1 i j).1,
    ContDiff.sum fun r _ => (ExtSimplex.contDiff_mixWeight r).mul contDiff_const, fun s => by
      simp [mix, Prod.fst_sum, Finset.sum_apply]⟩
  smooth_b j := ⟨fun v => ∑ r, ExtSimplex.mixWeight r v * ((a r).1.1 i j).2,
    ContDiff.sum fun r _ => (ExtSimplex.contDiff_mixWeight r).mul contDiff_const, fun s => by
      simp [mix, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]⟩
  lt j s := S.lt _ (S.mix a s).2 i j
  a_mono j j' hj s := (S.mono _ (S.mix a s).2 i hj).1
  b_mono j j' hj s := (S.mono _ (S.mix a s).2 i hj).2

theorem mix_apply (a : Fin (l + 1) → S.carrier) (s : ExtSimplex l) (q : ℝ × ℝ) :
    (S.mix a s).1.2 q = ∑ i, ExtSimplex.mixWeight i s.1 * (a i).1.2 q := by
  simp [mix, Prod.snd_sum, Finset.sum_apply]

/-- The simplex of planar bordisms with given vertices. -/
def simplex (a : Fin (l + 1) → S.carrier) : PlanarFamily 1 k l where
  I := S.cuts a
  h _ y := ∑ i, ExtSimplex.mixWeight i y.1 * (a i).1.2 y.2
  contDiff _ := ContDiff.sum fun i _ => ((ExtSimplex.contDiff_mixWeight i).comp contDiff_fst).mul
    ((S.contDiff _ (a i).2).comp contDiff_snd)
  bounded := S.bounded.imp fun _ hR _ s x t ht hx => by
    rw [← mix_apply] at hx
    exact hR _ (S.mix a s).2 x _ (ht 0) (hx.symm ▸ ht 1)
  disjoint _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  cut_zero _ j s x t ht hx hj := by
    simp only [← mix_apply] at hx ⊢
    exact S.cut_zero _ (S.mix a s).2 j x _ (ht 0) (hx.symm ▸ ht 1) hj
  cut_one _ j s x t ht hx hj := by
    simp only [← mix_apply] at hx ⊢
    exact S.cut_one _ (S.mix a s).2 j x _ (ht 0) (hx.symm ▸ ht 1) (hx.symm ▸ hj)

/-- The faces of a simplex with given vertices. -/
theorem toTuple_simplex_spatial {l' : ℕ} (a : Fin (l + 1) → S.carrier)
    {f : Fin (l' + 1) → Fin (l + 1)} (hf : Function.Injective f) :
    (S.simplex a).toTuple.spatial f = (S.simplex (a ∘ f)).toTuple := by
  have hm : ∀ s, S.mix a (ExtSimplex.map f s) = S.mix (a ∘ f) s := fun s =>
    Subtype.ext (ExtSimplex.sum_mixWeight_pushforward hf s.1 fun i => (a i).1)
  have hI : ((S.simplex a).spatial f).I = (S.simplex (a ∘ f)).I := funext fun i =>
    IntSimplex.ext (funext fun j => funext fun s => congrArg (fun c => (c.1.1 i j).1) (hm s))
      (funext fun j => funext fun s => congrArg (fun c => (c.1.1 i j).2) (hm s))
  rw [PlanarFamily.toTuple_spatial]
  refine PlanarFamily.toTuple_eq hI fun _ => Set.ext fun x => and_congr (Eq.congr_left ?_)
    (by rw [hI])
  exact ExtSimplex.sum_mixWeight_pushforward hf x.2.2.1 fun i => (a i).1.2 (x.1 0, x.2.1 0)

/-- Selecting cuts of the vertices selects cuts of the simplex. -/
theorem toTuple_simplex_reindex {k' : Fin 3 → ℕ} (S' : PlanarSpace k')
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (a : Fin (l + 1) → S.carrier)
    (a' : Fin (l + 1) → S'.carrier) (h₁ : ∀ r i j, (a' r).1.1 i j = (a r).1.1 i (g i j))
    (h₂ : ∀ r, (a' r).1.2 = (a r).1.2) :
    (S.simplex a).toTuple.reindex g = (S'.simplex a').toTuple := by
  have hI : ((S.simplex a).reindex g).I = (S'.simplex a').I := funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => by
      simp [simplex, cuts, mix, PlanarFamily.reindex, IntSimplex.reindex, Prod.fst_sum, h₁])
    (funext fun j => funext fun s => by
      simp [simplex, cuts, mix, PlanarFamily.reindex, IntSimplex.reindex, Prod.fst_sum,
        Prod.snd_sum, h₁])
  rw [PlanarFamily.toTuple_reindex]
  refine PlanarFamily.toTuple_eq hI fun _ => Set.ext fun x => and_congr (Eq.congr_left ?_)
    (by rw [hI])
  change ∑ r, ExtSimplex.mixWeight r x.2.2.1 * (a r).1.2 (x.1 0, x.2.1 0) =
    ∑ r, ExtSimplex.mixWeight r x.2.2.1 * (a' r).1.2 (x.1 0, x.2.1 0)
  simp only [h₂]

/-- Where the members have the same cuts and hypersurfaces, the simplex is constant. -/
theorem toTuple_simplex_reindex_eq_spatial {k' : Fin 3 → ℕ}
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h₁ : ∀ c ∈ S.carrier, ∀ c' ∈ S.carrier, ∀ i j, c.1 i (g i j) = c'.1 i (g i j))
    (h₂ : ∀ c ∈ S.carrier, ∀ c' ∈ S.carrier, ∀ x t,
      t ∈ Ioo (c.1 0 (g 0 0)).1 (c.1 0 (g 0 (Fin.last _))).2 →
        c.2 (x, t) ∈ Ioo (c.1 1 (g 1 0)).1 (c.1 1 (g 1 (Fin.last _))).2 → c'.2 (x, t) = c.2 (x, t))
    (a : Fin (l + 1) → S.carrier) (b : Fin 1 → S.carrier) :
    (S.simplex a).toTuple.reindex g = ((S.simplex b).toTuple.reindex g).spatial fun _ => 0 := by
  rw [PlanarFamily.toTuple_reindex, PlanarFamily.toTuple_reindex, PlanarFamily.toTuple_spatial]
  have hI : ((S.simplex a).reindex g).I = (((S.simplex b).reindex g).spatial fun _ => 0).I :=
    funext fun i => IntSimplex.ext
      (funext fun j => funext fun s => congrArg Prod.fst (h₁ _ (S.mix a s).2 _ (S.mix b _).2 i j))
      (funext fun j => funext fun s => congrArg Prod.snd (h₁ _ (S.mix a s).2 _ (S.mix b _).2 i j))
  refine PlanarFamily.toTuple_eq hI fun _ => Set.ext fun x => ?_
  let c := S.mix a x.2.2
  let c' := S.mix b (ExtSimplex.map (fun _ => 0) x.2.2)
  refine (and_congr (Eq.congr_left (S.mix_apply a x.2.2 _).symm) Iff.rfl).trans (Iff.trans ?_
    (and_congr (Eq.congr_left (S.mix_apply b (ExtSimplex.map (fun _ => 0) x.2.2) _).symm)
      (by rw [← hI])).symm)
  refine and_congr_left fun hx => ⟨fun hc => ?_, fun hc => ?_⟩
  · refine (h₂ _ c.2 _ c'.2 _ _ (hx 0) ?_).trans hc
    rw [hc]
    exact hx 1
  · have hx' := hI ▸ hx
    refine (h₂ _ c'.2 _ c.2 _ _ (hx' 0) ?_).trans hc
    rw [hc]
    exact hx' 1

/-- A vertex is the planar bordism of any function with the same hypersurface. -/
theorem toTuple_simplex_zero (b : Fin 1 → S.carrier) {I : ∀ i : Fin 3, IntSimplex (k i) 0}
    {h : ℝ × ℝ → ℝ} (hp : IsGraphBordism I h)
    (h₁ : ∀ i j s, (b 0).1.1 i j = ((I i).a j s, (I i).b j s))
    (h₂ : ∀ s x t y, t ∈ Ioo ((I 0).a 0 s) ((I 0).b (Fin.last _) s) →
      y ∈ Ioo ((I 1).a 0 s) ((I 1).b (Fin.last _) s) → ((b 0).1.2 (x, t) = y ↔ h (x, t) = y)) :
    (S.simplex b).toTuple = (PlanarFamily.ofGraph hp).toTuple := by
  have hb : ∀ s, S.mix b s = b 0 := fun s => Subtype.ext (by
    have hs := ExtSimplex.sum_mixWeight s
    rw [Fin.sum_univ_one] at hs
    change ∑ i, ExtSimplex.mixWeight i s.1 • (b i).1 = _
    rw [Fin.sum_univ_one, hs, one_smul])
  have hI : (S.simplex b).I = (PlanarFamily.ofGraph hp).I := funext fun i => IntSimplex.ext
    (funext fun j => funext fun s =>
      (congrArg (fun c => (c.1.1 i j).1) (hb s)).trans (congrArg Prod.fst (h₁ i j s)))
    (funext fun j => funext fun s =>
      (congrArg (fun c => (c.1.1 i j).2) (hb s)).trans (congrArg Prod.snd (h₁ i j s)))
  refine PlanarFamily.toTuple_eq hI fun _ => Set.ext fun x => ?_
  refine (and_congr (Eq.congr_left (S.mix_apply b x.2.2 _).symm) (by rw [hI])).trans ?_
  rw [hb]
  exact and_congr_left fun hx => h₂ x.2.2 _ _ _ (hx 0) (hx 1)

variable {K : Fin 3 → SimplexCategory} (T : PlanarSpace fun i => (K i).len)

/-- A member as a framed bordism. -/
def vertex (c : T.carrier) : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
  (T.simplex (l := 0) fun _ => c).toTuple

/-- The straight path between two members. -/
def edge (c c' : T.carrier) : SSet.Edge (T.vertex c) (T.vertex c') :=
  have hf (j : Fin 2) {b : Fin 1 → T.carrier} (hb : ![c, c'] ∘ ⇑(SimplexCategory.δ j) = b) :
      (T.simplex ![c, c']).toTuple.spatial (SimplexCategory.δ j) = (T.simplex b).toTuple :=
    hb ▸ T.toTuple_simplex_spatial _ (SimplexCategory.mono_iff_injective.1 inferInstance)
  SSet.Edge.mk (X := ((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op K)) (T.simplex ![c, c']).toTuple
    (hf 1 (funext fun j => by fin_cases j; rfl)) (hf 0 (funext fun j => by fin_cases j; rfl))

/-- Straight paths compose. -/
def triangle (c c' c'' : T.carrier) :
    SSet.Edge.CompStruct (T.edge c c') (T.edge c' c'') (T.edge c c'') :=
  have hf (j : Fin 3) {b : Fin 2 → T.carrier} (hb : ![c, c', c''] ∘ ⇑(SimplexCategory.δ j) = b) :
      (T.simplex ![c, c', c'']).toTuple.spatial (SimplexCategory.δ j) = (T.simplex b).toTuple :=
    hb ▸ T.toTuple_simplex_spatial _ (SimplexCategory.mono_iff_injective.1 inferInstance)
  SSet.Edge.CompStruct.mk (T.simplex ![c, c', c'']).toTuple
    (hf 2 (funext fun j => by fin_cases j <;> rfl))
    (hf 0 (funext fun j => by fin_cases j <;> rfl))
    (hf 1 (funext fun j => by fin_cases j <;> rfl))

end PlanarSpace

end HigherFusion

end
