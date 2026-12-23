import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.InstantonFloer.FramingChain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings

/-!
# Complex linear maps carry the complex orientation to the complex orientation

A complex linear map with finite dimensional kernel and cokernel has a canonical orientation, given
by its complex framings.  Along a path of such maps the orientation of the first is carried to that
of the last, whatever chain of real framings is used for the transport.

## Main results

* `SingularInstanton.FramesOn.eventually_isFraming`: a framing of one map of a path frames the maps
  nearby.
* `SingularInstanton.TransportSign.eq_one_of_isComplexFraming`: the transported sign is one.
-/

open Set Filter Topology

noncomputable section

namespace SingularInstanton

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {a b t₀ : ℝ}
  {f₀ f₁ g c : Border U T} {s : ℤ}

/-- The functions of a framing as a linear map. -/
private def equations {D : U → T} (hc : c.IsFraming D U0 T0 Q0) : U0 →ₗ[ℝ] Fin c.n → ℝ where
  toFun u := c.Q u
  map_add' u v := hc.2.2.1 u u.2 v v.2
  map_smul' r u := hc.2.2.2.1 r u u.2

/-- The extended map of a framing as a linear map. -/
private def extended {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hc : c.IsFraming D U0 T0 Q0) : U0 × (Fin c.m → ℝ) →ₗ[ℝ] T × (Fin c.n → ℝ) :=
  ((IsLinearMap.mk' _ hD).coprod (Fintype.linearCombination ℝ c.ψ)).prod
    ((equations hc).coprod c.M.mulVecLin)

variable {D : ℝ → U → T}

/-- **Framings are open**: a framing of one map of a path frames the maps nearby. -/
theorem FramesOn.eventually_isFraming (hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u)
    (hg : FramesOn D (U0 : Set U) T0 Q0 a b g) (ht₀ : t₀ ∈ Icc a b)
    (hc : c.IsFraming (D t₀) U0 T0 Q0) :
    ∀ᶠ t in 𝓝[Icc a b] t₀, c.IsFraming (D t) U0 T0 Q0 := by
  -- the solutions of the equations extended by `g` for the vectors of `c` and the new equations
  let w : Fin c.m ⊕ Fin g.n → T × (Fin g.n → ℝ) :=
    Sum.elim (fun j => (-c.ψ j, 0)) fun i => (0, Pi.single i 1)
  have hw (k) : (w k).1 ∈ T0 := by
    rcases k with j | i
    exacts [T0.neg_mem (hc.1 j), T0.zero_mem]
  let S (t : ℝ) (k : Fin c.m ⊕ Fin g.n) : U × (Fin g.m → ℝ) :=
    Border.solve (D t) U0 g.ψ g.Q g.M (w k)
  have hS {t : ℝ} (ht : t ∈ Icc a b) (k) :
      (S t k).1 ∈ U0 ∧ Border.extend (D t) g.ψ g.Q g.M (S t k) = w k :=
    Border.solve_spec ((hg.1 t ht).2.2.2.2 _ (hw k) _).exists
  let v (t : ℝ) (k : Fin c.m ⊕ Fin g.n) : (Fin g.m → ℝ) × (Fin c.n → ℝ) :=
    ((S t k).2, c.Q (S t k).1 + c.M.mulVec (Sum.elim (fun j => Pi.single j 1) 0 k))
  have hv {t : ℝ} (ht : t ∈ Icc a b) (x : Fin c.m ⊕ Fin g.n → ℝ) : ∃ z : U0 × (Fin g.m → ℝ),
      ∑ k, x k • v t k = (z.2, c.Q z.1 + c.M.mulVec fun j => x (.inl j)) ∧
        extended (hD t ht) (hg.1 t ht) z = (-∑ j, x (.inl j) • c.ψ j, fun i => x (.inr i)) := by
    let σ (k) : U0 × (Fin g.m → ℝ) := (⟨(S t k).1, (hS ht k).1⟩, (S t k).2)
    refine ⟨∑ k, x k • σ k, ?_, ?_⟩
    · let e : Fin c.m ⊕ Fin g.n → Fin c.m → ℝ := Sum.elim (fun j => Pi.single j 1) 0
      have h1 : ∑ k, x k • e k = fun j => x (.inl j) := funext fun j => by
        simp [e, Finset.sum_apply, Pi.single_apply]
      have h2 : ∑ k, x k • v t k = ((LinearMap.snd ℝ U0 (Fin g.m → ℝ)).prod
          (equations hc ∘ₗ LinearMap.fst ℝ _ _)) (∑ k, x k • σ k) +
            (0, c.M.mulVecLin (∑ k, x k • e k)) := by
        rw [map_sum, map_sum, ← LinearMap.inr_apply (R := ℝ), map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, map_smul, ← smul_add]
        exact congrArg _ (Prod.ext (add_zero _).symm rfl)
      rw [h2, h1]
      exact Prod.ext (add_zero _) rfl
    · have h1 : extended (hD t ht) (hg.1 t ht) (∑ k, x k • σ k) = ∑ k, x k • w k := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (hS ht k).2)
      rw [h1]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [w, Prod.fst_sum]
      · simp [w, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hvc : ContinuousWithinAt v (Icc a b) t₀ := by
    refine continuousWithinAt_pi.2 fun k => ((hg.2 _ (hw k) _).1 t₀ ht₀).prodMk
      (continuousWithinAt_pi.2 fun i => ?_)
    exact ((hg.2 _ (hw k) _).2 _ (hc.2.1 i) t₀ ht₀).add continuousWithinAt_const
  have hlin : LinearIndependent ℝ (v t₀) := by
    refine Fintype.linearIndependent_iff.2 fun x hx => ?_
    obtain ⟨z, hz, hz'⟩ := hv ht₀ x
    rw [hx] at hz
    have h1 : z.2 = 0 := (congrArg Prod.fst hz).symm
    have h2 : c.Q z.1 + c.M.mulVec (fun j => x (.inl j)) = 0 := (congrArg Prod.snd hz).symm
    have h3 : D t₀ z.1 + ∑ j, x (.inl j) • c.ψ j = 0 := by
      have h4 : D t₀ z.1 + ∑ j, z.2 j • g.ψ j = -∑ j, x (.inl j) • c.ψ j := congrArg Prod.fst hz'
      rw [h1] at h4
      simpa [eq_neg_iff_add_eq_zero] using h4
    have h5 := (hc.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := ((z.1 : U), fun j => x (.inl j)))
      (y₂ := 0) ⟨z.1.2, Prod.ext h3 h2⟩ ⟨U0.zero_mem, (extended (hD t₀ ht₀) hc).map_zero⟩
    have h6 : z = 0 := Prod.ext (Subtype.ext (congrArg Prod.fst h5)) h1
    rw [h6, map_zero] at hz'
    rintro (j | i)
    exacts [congrFun (congrArg Prod.snd h5) j, (congrFun (congrArg Prod.snd hz') i).symm]
  filter_upwards [hvc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hlin),
    self_mem_nhdsWithin] with t ht hab
  refine FarFloer.Taubes.isFraming_of_injective (hD t hab) (hg.1 t hab)
    (hc.index_eq (hD t₀ ht₀) (hg.1 t₀ ht₀)) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 fun x hx hx0 => ?_
  obtain ⟨z, hz, hz'⟩ := hv hab (Sum.elim x.2 (g.Q x.1))
  have h1 : D t x.1 + ∑ j, x.2 j • c.ψ j = 0 := congrArg Prod.fst hx0
  have h2 : c.Q x.1 + c.M.mulVec x.2 = 0 := congrArg Prod.snd hx0
  -- the solution is the unknown itself
  obtain ⟨h3, h4⟩ : (z.1 : U) = x.1 ∧ z.2 = 0 := Prod.ext_iff.1 <|
    ((hg.1 t hab).2.2.2.2 (-∑ j, x.2 j • c.ψ j)
      (T0.neg_mem (T0.sum_mem fun j _ => T0.smul_mem _ (hc.1 j))) (g.Q x.1)).unique
        (y₁ := ((z.1 : U), z.2)) (y₂ := (x.1, 0)) ⟨z.1.2, hz'⟩
        ⟨hx, Prod.ext (by simpa [Border.extend, eq_neg_iff_add_eq_zero] using h1)
          (by simp [Border.extend])⟩
  have h5 := Fintype.linearIndependent_iff.1 ht _ (hz.trans (Prod.ext h4 (h3 ▸ h2)))
  have h6 : x.2 = 0 := funext fun j => h5 (.inl j)
  have h7 : g.Q x.1 = 0 := funext fun i => h5 (.inr i)
  have h8 := ((hg.1 t hab).2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (x.1, 0)) (y₂ := 0)
    ⟨hx, Prod.ext (by simpa [Border.extend, h6] using h1) (by simpa [Border.extend] using h7)⟩
    ⟨U0.zero_mem, (extended (hD t hab) (hg.1 t hab)).map_zero⟩
  exact Prod.ext (congrArg Prod.fst h8 :) h6

/-- A complex framing is a framing. -/
theorem Border.IsComplexFraming.isFraming {D : U → T} {J : U → U} {I : T → T}
    (h : c.IsComplexFraming D J I U0 T0 Q0) : c.IsFraming D U0 T0 Q0 := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h
  exact h

section Complex

variable {J : U → U} {K : T →ₗ[ℝ] T} (hJ : IsLinearMap ℝ fun u : U0 => J u)
  (hJU : ∀ u ∈ U0, J u ∈ U0) (hJJ : ∀ u ∈ U0, J (J u) = -u) (hKT : ∀ f ∈ T0, K f ∈ T0)
  (hKK : ∀ f ∈ T0, K (K f) = -f) (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : U0 => q u)
  (hsep : ∀ u ∈ U0, (∀ q ∈ Q0, q u = 0) → u = 0) (hQJ : ∀ q ∈ Q0, (fun u => -q (J u)) ∈ Q0)

include hJ hJU hJJ hKT hKK hQ hsep hQJ

/-- A complex linear map with a framing has a complex one. -/
private theorem exists_complex {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hDJ : ∀ u ∈ U0, D (J u) = K (D u)) (hg : g.IsFraming D U0 T0 Q0) :
    ∃ k : Border U T, k.IsComplexFraming D J K U0 T0 Q0 :=
  (FurtherProofs.InstantonKnot.exists_isComplexFraming_of_isFraming (Ψ := T0) hg hg.1 hD hJ hJU
    hJJ (K ∘ₗ T0.subtype).isLinear hKT hKK hKT hDJ hQ hsep hQJ).imp fun _ h => h.1

/-- Along complex linear maps that one border frames, its sign against the complex framings is
constant. -/
theorem FramesOn.relSign_complex (hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u)
    (hDJ : ∀ t ∈ Icc a b, ∀ u ∈ U0, D t (J u) = K (D t u))
    (hg : FramesOn D (U0 : Set U) T0 Q0 a b g) (hab : a ≤ b)
    (h₀ : f₀.IsComplexFraming (D a) J K U0 T0 Q0) (h₁ : f₁.IsComplexFraming (D b) J K U0 T0 Q0) :
    relSign (D a) (U0 : Set U) T0 Q0 f₀ g = relSign (D b) (U0 : Set U) T0 Q0 f₁ g := by
  -- the sign does not depend on the complex framing
  have hone {t : ℝ} (ht : t ∈ Icc a b) {k l : Border U T}
      (hk : k.IsComplexFraming (D t) J K U0 T0 Q0) (hl : l.IsComplexFraming (D t) J K U0 T0 Q0) :
      relSign (D t) (U0 : Set U) T0 Q0 k g = relSign (D t) (U0 : Set U) T0 Q0 l g := by
    have h1 := hk.isFraming.index_eq (hD t ht) hl.isFraming
    rw [← relSign_mul (hD t ht) hk.isFraming hl.isFraming (hg.1 t ht) h1
      (hl.isFraming.index_eq (hD t ht) (hg.1 t ht)),
      FarFloer.Taubes.relSign_eq_one_of_isComplexFraming_of_mem (hD t ht) hJU (hDJ t ht) hKT hKK
        hk hl h1, one_mul]
  have hex (t) : ∃ k : Border U T, t ∈ Icc a b → k.IsComplexFraming (D t) J K U0 T0 Q0 := by
    by_cases ht : t ∈ Icc a b
    · exact (exists_complex hJ hJU hJJ hKT hKK hQ hsep hQJ (hD t ht) (hDJ t ht) (hg.1 t ht)).imp
        fun _ h _ => h
    · exact ⟨f₀, fun h => absurd h ht⟩
  choose C hC using hex
  have hc : ContinuousOn (fun t => relSign (D t) (U0 : Set U) T0 Q0 (C t) g) (Icc a b) := by
    intro t₀ ht₀
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (hg.eventually_isFraming hD ht₀ (hC t₀ ht₀).isFraming)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ hε)] with t ht
    -- the complex framing at `t₀` frames the maps between `t₀` and `t`
    have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht.1
    have hfr (r) (hr : r ∈ uIcc t₀ t) : (C t₀).IsFraming (D r) U0 T0 Q0 := hball
      ⟨(convex_ball t₀ ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) ht.2 hr, hsub hr⟩
    have hC' : (C t₀).IsComplexFraming (D t) J K U0 T0 Q0 := by
      obtain ⟨k, l, ψ, Q, M, h1, h2, -⟩ := hC t₀ ht₀
      exact ⟨k, l, ψ, Q, M, h1, h2, hfr t right_mem_uIcc⟩
    rw [hone ht.1 (hC t ht.1) hC']
    exact relSign_eq_of_continuousOn (fun r hr => hD r (hsub hr)) hfr
      (fun r hr => hg.1 r (hsub hr)) (hC'.isFraming.index_eq (hD t ht.1) (hg.1 t ht.1))
      (fun w hw y => ⟨((hg.2 w hw y).1).mono hsub, fun q hq => ((hg.2 w hw y).2 q hq).mono hsub⟩)
      right_mem_uIcc left_mem_uIcc
  rw [hone ⟨le_rfl, hab⟩ h₀ (hC a ⟨le_rfl, hab⟩), hone ⟨hab, le_rfl⟩ h₁ (hC b ⟨hab, le_rfl⟩)]
  exact isPreconnected_Icc.constant hc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩

/-- The sign of a chain of framings of complex linear maps that ends with a complex framing is that
of its first framing against the complex ones. -/
theorem FramingChain.eq_relSign_of_isComplexFraming
    (hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u)
    (hDJ : ∀ t ∈ Icc a b, ∀ u ∈ U0, D t (J u) = K (D t u))
    (h : FramingChain D (U0 : Set U) T0 Q0 a b f₀ f₁ s) (hf : f₀.IsFraming (D a) U0 T0 Q0)
    (hc : c.IsComplexFraming (D a) J K U0 T0 Q0) (h₁ : f₁.IsComplexFraming (D b) J K U0 T0 Q0) :
    s = relSign (D a) (U0 : Set U) T0 Q0 f₀ c := by
  have key {a b' : ℝ} {f₀ g c d : Border U T} (hab : a ≤ b')
      (hD : ∀ t ∈ Icc a b', IsLinearMap ℝ fun u : U0 => D t u)
      (hDJ : ∀ t ∈ Icc a b', ∀ u ∈ U0, D t (J u) = K (D t u))
      (hg : FramesOn D (U0 : Set U) T0 Q0 a b' g) (hf : f₀.IsFraming (D a) U0 T0 Q0)
      (hc : c.IsComplexFraming (D a) J K U0 T0 Q0) (hd : d.IsComplexFraming (D b') J K U0 T0 Q0) :
      relSign (D a) (U0 : Set U) T0 Q0 f₀ g * relSign (D b') (U0 : Set U) T0 Q0 g d =
        relSign (D a) (U0 : Set U) T0 Q0 f₀ c := by
    have ha : a ∈ Icc a b' := ⟨le_rfl, hab⟩
    rw [relSign_comm (f := g) (g := d) (hD b' ⟨hab, le_rfl⟩), ← hg.relSign_complex hJ hJU hJJ
      hKT hKK hQ hsep hQJ hD hDJ hab hc hd, relSign_comm (f := c) (g := g) (hD a ha),
      relSign_mul (hD a ha) hf (hg.1 a ha) hc.isFraming (hf.index_eq (hD a ha) (hg.1 a ha))
        ((hg.1 a ha).index_eq (hD a ha) hc.isFraming)]
  induction h generalizing c with
  | single hab hg => exact (key hab.le hD hDJ hg hf hc h₁)
  | @cons a e b f₀ f₁ g s hab hg h ih =>
    have he : e ∈ Icc a b := ⟨hab.le, h.lt.le⟩
    obtain ⟨d, hd⟩ := exists_complex hJ hJU hJJ hKT hKK hQ hsep hQJ (hD e he) (hDJ e he)
      (hg.1 e ⟨hab.le, le_rfl⟩)
    rw [ih (fun t ht => hD t ⟨hab.le.trans ht.1, ht.2⟩)
      (fun t ht => hDJ t ⟨hab.le.trans ht.1, ht.2⟩) (hg.1 e ⟨hab.le, le_rfl⟩) hd h₁]
    exact key hab.le (fun t ht => hD t ⟨ht.1, ht.2.trans h.lt.le⟩)
      (fun t ht => hDJ t ⟨ht.1, ht.2.trans h.lt.le⟩) hg hf hc hd

/-- **Complex linear maps carry the complex orientation to the complex orientation**: two complex
framings differ by the sign one after transport along complex linear maps. -/
theorem TransportSign.eq_one_of_isComplexFraming
    (hDJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U0, D t (J u) = K (D t u))
    (h : TransportSign D (U0 : Set U) T0 Q0 f₀ f₁ s)
    (h₀ : f₀.IsComplexFraming (D 0) J K U0 T0 Q0)
    (h₁ : f₁.IsComplexFraming (D 1) J K U0 T0 Q0) : s = 1 := by
  obtain ⟨h2, h3⟩ := transportSign_iff_framingChain.1 h
  have hD (t) (ht : t ∈ Icc (0 : ℝ) 1) : IsLinearMap ℝ fun u : U0 => D t u := by
    obtain ⟨⟨E, hE, h4⟩, -⟩ := h2 t ht
    obtain rfl := SetLike.coe_injective hE
    exact h4
  rw [h3.eq_relSign_of_isComplexFraming hJ hJU hJJ hKT hKK hQ hsep hQJ hD hDJ h₀.isFraming h₀ h₁]
  exact relSign_self h₀.isFraming U0.zero_mem T0.zero_mem (hD 0 ⟨le_rfl, zero_le_one⟩).map_zero

end Complex

end SingularInstanton
