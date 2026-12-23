/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.DoubleLabels
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.UnitPoint

/-!
# Two points are made beside a third one, and it is cancelled with its neighbour

A sphere with three points is glued, at the first or the last of them, with a sphere whose second
point has the trivial label.  In the glued surface two points are made in a disc, and two others
are cancelled there.  The result is a multiple of the glueing along the other end, and the factors
depend on one label each.  The surfaces are given by their cuts only.

## Main results

* `LevelVacua.exists_isPairLabelling_line`: the labels of three surfaces in a line.
* `LevelVacua.finrank_obj_unit`: the space of a sphere with the labels `v`, `1`, `v̂` is a line.
* `LevelVacua.exists_cancel_eq_smul_of_cuts`: the cancellation.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus Set
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ]

section Labels

variable {C A B CA AB Z : MarkedSurface} {p : C.points} {j a : A.points} {b : B.points}
  {a' : CA.points} {j' : AB.points} {c₁ : _}
  {G : (C.union A).Glueing (sumInl _ _ p) (sumInr _ _ j) c₁ CA} {d : _}
  {H : (A.union B).Glueing (sumInl _ _ a) (sumInr _ _ b) d AB} {c₂ : _}
  {G' : (C.union AB).Glueing (sumInl _ _ p) (sumInr _ _ j') c₂ Z} {d₁ : _}
  {H' : (CA.union B).Glueing (sumInl _ _ a') (sumInr _ _ b) d₁ Z}
  {lC : C.points → Λ} {lA : A.points → Λ} {lB : B.points → Λ} {lCA : CA.points → Λ}
  {m : Z.points → Λ}

/-- The labels of three surfaces in a line: the last two may be glued first. -/
theorem exists_isPairLabelling_line (ha' : G.collapse a' = Sum.inr a.1)
    (hj' : H.collapse j' = Sum.inl j.1)
    (hcomm : ∀ y, y ∉ range H'.seam → y ∉ range G'.seam →
      Equiv.sumAssoc _ _ _ (Sum.map G.collapse id (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y))
    (h : IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk A lA) (Z := Labeled.mk CA lCA) G)
    (k' : IsPairLabelling (A := Labeled.mk CA lCA) (B := Labeled.mk B lB) (Z := Labeled.mk Z m)
      H') :
    ∃ n : AB.points → Λ,
      IsPairLabelling (A := Labeled.mk A lA) (B := Labeled.mk B lB) (Z := Labeled.mk AB n) H ∧
      IsPairLabelling (A := Labeled.mk C lC) (B := Labeled.mk AB n) (Z := Labeled.mk Z m) G' := by
  obtain ⟨n, k⟩ := exists_isPairLabelling_of_glueing (A := Labeled.mk A lA)
    (B := Labeled.mk B lB) H (k'.label_right.trans (congrArg LabelSet.dual
      (h.label_eq a' (sumInr _ _ a) ha')))
  exact ⟨n, k, h.assoc k k' hj' fun y => hcomm y.1 ((H'.mem_points_iff y.1).1 y.2).1
    ((G'.mem_points_iff y.1).1 y.2).1⟩

end Labels

variable [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- The space of a sphere with three points and the labels `v`, `1`, `v̂` is a line. -/
theorem finrank_obj_unit {E : MarkedSurface} (hE : IsSphere E) (ε : Fin 3 ≃ E.points) (v : Λ) :
    Module.finrank ℂ
      (V.obj (Labeled.mk E (![v, LabelSet.one, LabelSet.dual v] ∘ ε.symm))) = 1 := by
  have h3 : IsSphere (standardSphere 3) := isSphere_markedSphere _ _
  have hs := fun i => congrArg ![v, LabelSet.one, LabelSet.dual v]
    ((standardNumbering 3).symm_apply_apply i)
  obtain ⟨f, -⟩ := exists_hom_of_equiv (X := Labeled.mk E (![v, LabelSet.one, LabelSet.dual v] ∘
      ε.symm)) (Y := Labeled.mk (standardSphere 3) (![v, LabelSet.one, LabelSet.dual v] ∘
      (standardNumbering 3).symm)) hE h3 (ε.symm.trans (standardNumbering 3)) fun x => hs _
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective (V.map f).hom.hom (bijective_map V f))]
  exact (finrank_threeSphere_unit _ 1 (hs 1)).1 ((hs 2).trans (congrArg _ (hs 0).symm))

section Core

variable {F W W' X D E E' Q : MarkedSurface} {y : Fin 3 ≃ F.points} {ε : Fin 3 ≃ E.points}
  {ε' : Fin 3 ≃ E'.points} {w : Option (Fin 3) ≃ W.points} {w' : Option (Fin 3) ≃ W'.points}
  {y₀ y₁ y₂ : F.points} {p : W.points} {p' : W'.points} {d : D.points} {o : Q.points}
  {z q : E.points} {z' q' : E'.points}
  {k₁ : _} {G : (F.union F).Glueing (sumInl _ _ y₀) (sumInr _ _ y₂) k₁ W}
  {k₂ : _} {H : (W.union D).Glueing (sumInl _ _ p) (sumInr _ _ d) k₂ X}
  {k₃ : _} {H' : (W'.union D).Glueing (sumInl _ _ p') (sumInr _ _ d) k₃ X}
  {k₄ : _} {G' : (F.union F).Glueing (sumInl _ _ y₀) (sumInr _ _ y₂) k₄ W'}
  {k₅ : _} {J : (F.union E).Glueing (sumInl _ _ y₁) (sumInr _ _ q) k₅ W}
  {k₆ : _} {J' : (F.union E').Glueing (sumInl _ _ y₁) (sumInr _ _ q') k₆ W'}
  {k₇ : _} {J₃ : (F.union Q).Glueing (sumInl _ _ y₁) (sumInr _ _ o) k₇ X}
  {k₈ : _} {K : (E.union D).Glueing (sumInl _ _ z) (sumInr _ _ d) k₈ Q}
  {k₉ : _} {K' : (E'.union D).Glueing (sumInl _ _ z') (sumInr _ _ d) k₉ Q}

/-- The cancellation for surfaces given by their cuts. -/
theorem exists_cancel_eq_smul_of_cuts (hV : HasSymmetricUnion V) (hF : IsSphere F)
    (hE : IsSphere E) (hE' : IsSphere E') (hQ : IsSphere Q) (hy₀ : y 0 = y₀) (hy₁ : y 1 = y₁)
    (hy₂ : y 2 = y₂) (hp : w none = p) (hp' : w' none = p') (hz : ε 1 = z) (hq : ε 2 = q)
    (hz' : ε' 1 = z') (hq' : ε' 2 = q')
    (hG : ∀ k, G.collapse (w k) = k.elim (Sum.inl (y 1).1) fun k =>
      if k = 2 then Sum.inl (y 2).1 else Sum.inr (y k).1)
    (hJ : ∀ k, J.collapse (w k) = k.elim (Sum.inr (ε 1).1) fun k =>
      if k = 1 then Sum.inr (ε 0).1 else Sum.inl (y k).1)
    (hG' : ∀ k, G'.collapse (w' k) = k.elim (Sum.inr (y 1).1) fun k =>
      if k = 0 then Sum.inr (y 0).1 else Sum.inl (y k).1)
    (hJ' : ∀ k, J'.collapse (w' k) = k.elim (Sum.inr (ε' 1).1) fun k =>
      if k = 1 then Sum.inr (ε' 0).1 else Sum.inl (y k).1)
    (ho : K.collapse o = Sum.inl (ε 2).1) (ho' : K'.collapse o = Sum.inl (ε' 2).1)
    (hc : ∀ z, z ∉ range H.seam → z ∉ range J₃.seam →
      Equiv.sumAssoc _ _ _ (Sum.map J.collapse id (H.collapse z)) =
        Sum.map id K.collapse (J₃.collapse z))
    (hc' : ∀ z, z ∉ range H'.seam → z ∉ range J₃.seam →
      Equiv.sumAssoc _ _ _ (Sum.map J'.collapse id (H'.collapse z)) =
        Sum.map id K'.collapse (J₃.collapse z))
    {L : Λ → Λ → Λ → F.points → Λ} (hL : ∀ x a v, L x a v = ![x, a, v] ∘ y.symm)
    {l l' : Λ → D.points → Λ}
    {b : ∀ x, V.obj (Labeled.mk F (L x LabelSet.one (LabelSet.dual x)))}
    (hb : ∀ x, b x ≠ 0) (t : ∀ a, V.obj (Labeled.mk D (l a)))
    (τ : ∀ a, Module.Dual ℂ (V.obj (Labeled.mk D (l' a)))) :
    ∃ f g h : Λ → ℂ, (∀ x, g x ≠ 0) ∧ (∀ x, h x ≠ 0) ∧
      ∀ (a x v : Λ) (m₁ : W.points → Λ) (m : X.points → Λ) (m₂ : W'.points → Λ)
        (h₁ : IsPairLabelling
          (A := Labeled.mk F (L x LabelSet.one (LabelSet.dual x)))
          (B := Labeled.mk F (L v a (LabelSet.dual x))) (Z := Labeled.mk W m₁) G)
        (h₂ : IsPairLabelling (A := Labeled.mk W m₁) (B := Labeled.mk D (l a))
          (Z := Labeled.mk X m) H)
        (h₃ : IsPairLabelling (A := Labeled.mk W' m₂) (B := Labeled.mk D (l' a))
          (Z := Labeled.mk X m) H')
        (h₄ : IsPairLabelling (A := Labeled.mk F (L v a (LabelSet.dual x)))
          (B := Labeled.mk F (L v LabelSet.one (LabelSet.dual v)))
          (Z := Labeled.mk W' m₂) G')
        (u : V.obj (Labeled.mk F (L v a (LabelSet.dual x)))),
        TensorProduct.rid ℂ _ ((τ a).lTensor _ (pairComponent V h₃
          (pairEmbedding V h₂ (pairEmbedding V h₁ (b x ⊗ₜ u) ⊗ₜ t a)))) =
          (f a * h v * g x) • pairEmbedding V h₄ (u ⊗ₜ b v) := by
  subst hy₀ hy₁ hy₂ hp hp' hz hq hz' hq'
  obtain rfl : L = fun x a v => ![x, a, v] ∘ y.symm :=
    funext fun x => funext fun a => funext (hL x a)
  have hlE {E : MarkedSurface} (hE : IsSphere E) (ε : Fin 3 ≃ E.points) (v : Λ) :
      ∃ s : V.obj (Labeled.mk E (![v, LabelSet.one, LabelSet.dual v] ∘ ε.symm)), s ≠ 0 := by
    have := Module.nontrivial_of_finrank_eq_succ (finrank_obj_unit V hE ε v)
    exact exists_ne 0
  choose s hs using hlE hE ε
  choose s' hs' using hlE hE' ε'
  -- the point of the unit glued in before and after
  let e : Fin 3 ≃ F.points := Fin.revPerm.trans y
  have he : ∀ v : Λ, ![LabelSet.dual v, LabelSet.one, LabelSet.dual (LabelSet.dual v)] ∘ y.symm =
      ![v, LabelSet.one, LabelSet.dual v] ∘ e.symm := fun v => funext fun z => by
    obtain ⟨i, rfl⟩ := y.surjective z
    have h : e.symm (y i) = Fin.rev i := congrArg Fin.rev (y.symm_apply_apply i)
    refine (congrArg _ (y.symm_apply_apply i)).trans (Eq.trans ?_ (congrArg _ h).symm)
    fin_cases i
    exacts [rfl, rfl, LabelSet.dual_dual v]
  let b₂ : ∀ v, V.obj (Labeled.mk F (![v, LabelSet.one, LabelSet.dual v] ∘ e.symm)) :=
    fun v => he v ▸ b (LabelSet.dual v)
  have hb₂ : ∀ v, b₂ v ≠ 0 := fun v => by
    have h : ∀ c (hc : ![LabelSet.dual v, LabelSet.one, LabelSet.dual (LabelSet.dual v)] ∘ y.symm =
        c), (hc ▸ b (LabelSet.dual v) : V.obj (Labeled.mk F c)) ≠ 0 := by
      rintro _ rfl
      exact hb _
    exact h _ (he v)
  obtain ⟨t₁, ht₁, hp₁⟩ := exists_pairEmbedding_swap_eq_smul V hV hF hE hF e ε y w (i := 2) (j := 1)
    G J hG hJ b₂ s hb₂ hs
  obtain ⟨t₂, ht₂, hp₂⟩ := exists_pairEmbedding_right_eq_smul V hV hF hE' hF y ε' y w' (i := 0)
    (j := 1) G' J' hG' hJ' b s' hb hs'
  -- the factor of the disc
  have hf : ∀ a, ∃ f₀ : ℂ, ∀ (n : Q.points → Λ) (k₁ : IsPairLabelling
      (A := Labeled.mk E (![a, LabelSet.one, LabelSet.dual a] ∘ ε.symm))
      (B := Labeled.mk D (l a)) (Z := Labeled.mk Q n) K) (k₂ : IsPairLabelling
      (A := Labeled.mk E' (![a, LabelSet.one, LabelSet.dual a] ∘ ε'.symm))
      (B := Labeled.mk D (l' a)) (Z := Labeled.mk Q n) K'),
      TensorProduct.rid ℂ _ ((τ a).lTensor _ (pairComponent V k₂
        (pairEmbedding V k₁ (s a ⊗ₜ t a)))) = f₀ • s' a := fun a => by
    by_cases h : ∃ n : Q.points → Λ, IsPairLabelling
      (A := Labeled.mk E (![a, LabelSet.one, LabelSet.dual a] ∘ ε.symm))
      (B := Labeled.mk D (l a)) (Z := Labeled.mk Q n) K ∧ IsPairLabelling
      (A := Labeled.mk E' (![a, LabelSet.one, LabelSet.dual a] ∘ ε'.symm))
      (B := Labeled.mk D (l' a)) (Z := Labeled.mk Q n) K'
    · obtain ⟨n, k₁, k₂⟩ := h
      obtain ⟨f₀, hf₀⟩ := (finrank_eq_one_iff_of_nonzero' _ (hs' a)).1 (finrank_obj_unit V hE' ε' a)
        (TensorProduct.rid ℂ _ ((τ a).lTensor _ (pairComponent V k₂
          (pairEmbedding V k₁ (s a ⊗ₜ t a)))))
      refine ⟨f₀, fun n' k₁' k₂' => ?_⟩
      obtain rfl : n' = n := funext fun q =>
        (k₁'.label_eq q ⟨_, ((K.mem_points_iff q).1 q.2).2⟩ rfl).trans (k₁.label_eq q _ rfl).symm
      exact hf₀.symm
    · exact ⟨0, fun n k₁ k₂ => (h ⟨n, k₁, k₂⟩).elim⟩
  choose f hf using hf
  refine ⟨fun a => f a * (t₁ 1 a / t₂ 1 a),
    fun x => t₁ 2 (LabelSet.dual x) / t₂ 2 (LabelSet.dual x), fun v => t₁ 0 v / t₂ 0 v,
    fun x => div_ne_zero (ht₁ _ _) (ht₂ _ _), fun v => div_ne_zero (ht₁ _ _) (ht₂ _ _),
    fun a x v m₁ m m₂ h₁ h₂ h₃ h₄ u => ?_⟩
  have hy (c : Fin 3 → Λ) (i : Fin 3) : (c ∘ y.symm) (y i) = c i :=
    congrArg c (y.symm_apply_apply i)
  have hm₁ : ∀ k, m₁ (w k) = k.elim LabelSet.one ![v, a, LabelSet.dual x] := by
    let c := ![x, LabelSet.one, LabelSet.dual x]
    let c' := ![v, a, LabelSet.dual x]
    rintro (_ | i)
    · exact (h₁.label_eq (w none) (sumInl _ _ (y 1)) (hG none)).trans (hy c 1)
    · fin_cases i
      · exact (h₁.label_eq (w (some 0)) (sumInr _ _ (y 0)) (hG (some 0))).trans (hy c' 0)
      · exact (h₁.label_eq (w (some 1)) (sumInr _ _ (y 1)) (hG (some 1))).trans (hy c' 1)
      · exact (h₁.label_eq (w (some 2)) (sumInl _ _ (y 2)) (hG (some 2))).trans (hy c 2)
  have hm₂ : ∀ k, m₂ (w' k) = k.elim LabelSet.one ![v, a, LabelSet.dual x] := by
    let c := ![v, LabelSet.one, LabelSet.dual v]
    let c' := ![v, a, LabelSet.dual x]
    rintro (_ | i)
    · exact (h₄.label_eq (w' none) (sumInr _ _ (y 1)) (hG' none)).trans (hy c 1)
    · fin_cases i
      · exact (h₄.label_eq (w' (some 0)) (sumInr _ _ (y 0)) (hG' (some 0))).trans (hy c 0)
      · exact (h₄.label_eq (w' (some 1)) (sumInl _ _ (y 1)) (hG' (some 1))).trans (hy c' 1)
      · exact (h₄.label_eq (w' (some 2)) (sumInl _ _ (y 2)) (hG' (some 2))).trans (hy c' 2)
  have hj {T R : MarkedSurface} (ρ : Fin 3 ≃ R.points) (ω : Option (Fin 3) ≃ T.points) {r : _}
      {I : (F.union R).Glueing (sumInl _ _ (y 1)) (sumInr _ _ (ρ 2)) r T} {q : T.points → Λ}
      (hI : ∀ k, I.collapse (ω k) = k.elim (Sum.inr (ρ 1).1) fun k =>
        if k = 1 then Sum.inr (ρ 0).1 else Sum.inl (y k).1)
      (hq : ∀ k, q (ω k) = k.elim LabelSet.one ![v, a, LabelSet.dual x]) : IsPairLabelling
        (A := Labeled.mk F (![v, a, LabelSet.dual x] ∘ y.symm))
        (B := Labeled.mk R (![a, LabelSet.one, LabelSet.dual a] ∘ ρ.symm))
        (Z := Labeled.mk T q) I := by
    have hρ (c : Fin 3 → Λ) (i : Fin 3) : (c ∘ ρ.symm) (ρ i) = c i :=
      congrArg c (ρ.symm_apply_apply i)
    let c := ![a, LabelSet.one, LabelSet.dual a]
    let c' := ![v, a, LabelSet.dual x]
    refine label_eq_of_collapse I rfl ((hρ c 2).trans (congrArg LabelSet.dual (hy c' 1)).symm)
      fun z z' e => ?_
    obtain ⟨k, rfl⟩ := ω.surjective z
    have e' := (hI k).symm.trans e
    rcases k with _ | i
    · obtain rfl : sumInr _ _ (ρ 1) = z' := Subtype.ext e'
      exact (hq none).trans (hρ c 1).symm
    · fin_cases i
      · obtain rfl : sumInl _ _ (y 0) = z' := Subtype.ext e'
        exact (hq (some 0)).trans (hy c' 0).symm
      · obtain rfl : sumInr _ _ (ρ 0) = z' := Subtype.ext e'
        exact (hq (some 1)).trans (hρ c 0).symm
      · obtain rfl : sumInl _ _ (y 2) = z' := Subtype.ext e'
        exact (hq (some 2)).trans (hy c' 2).symm
  have j₁ := hj ε w hJ hm₁
  have j₂ := hj ε' w' hJ' hm₂
  obtain ⟨n, k₁, j₃⟩ := exists_isPairLabelling_line (hJ none) ho hc j₁ h₂
  obtain ⟨n', k₂, j₃'⟩ := exists_isPairLabelling_line (hJ' none) ho' hc' j₂ h₃
  obtain rfl : n' = n := funext fun q => (j₃' (sumInr _ _ q)).symm.trans (j₃ (sumInr _ _ q))
  have hsub {S : MarkedSurface} (hS : IsSphere S) (r : S.points → Λ) :
      Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
        (Labeled.mk S r).toMarkedSurface.surface.carrier ℤ 1) := hS.subsingleton_cohomology
  have := hsub hF (![v, a, LabelSet.dual x] ∘ y.symm)
  have := hsub hQ n'
  have key : ∀ (x' : Λ) (_ : x' = x) (c : F.points → Λ)
      (hc : ![x', LabelSet.one, LabelSet.dual x'] ∘ y.symm = c), ∃ h' : IsPairLabelling
        (A := Labeled.mk F c) (B := Labeled.mk F (![v, a, LabelSet.dual x] ∘ y.symm))
        (Z := Labeled.mk W m₁) G, pairEmbedding V h₁ (b x ⊗ₜ u) =
          pairEmbedding V h' ((hc ▸ b x' : V.obj (Labeled.mk F c)) ⊗ₜ u) := by
    rintro _ rfl _ rfl
    exact ⟨h₁, rfl⟩
  obtain ⟨h₁', e₁⟩ := key _ (LabelSet.dual_dual x) _ (he (LabelSet.dual x))
  have e₂ : pairEmbedding V h₁ (b x ⊗ₜ u) =
      (t₁ 0 v * t₁ 1 a * t₁ 2 (LabelSet.dual x)) • pairEmbedding V j₁ (u ⊗ₜ s a) :=
    e₁.trans ((hp₁ ![v, a, LabelSet.dual x] m₁ h₁' j₁ u).trans (by rw [Fin.prod_univ_three]; rfl))
  have e₃ : pairEmbedding V h₄ (u ⊗ₜ b v) =
      (t₂ 0 v * t₂ 1 a * t₂ 2 (LabelSet.dual x)) • pairEmbedding V j₂ (u ⊗ₜ s' a) :=
    (hp₂ ![v, a, LabelSet.dual x] m₂ h₄ j₂ u).trans (by rw [Fin.prod_univ_three]; rfl)
  have e₄ := pairEmbedding_assoc j₁ k₁ j₃ h₂ (hJ none) ho hc V u (s a) (t a)
  have e₅ := pairComponent_pairEmbedding_assoc j₂ k₂ j₃ h₃ (hJ' none) ho' hc' V u
    (pairEmbedding V k₁ (s a ⊗ₜ t a))
  have e₆ {M N P : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
      [AddCommGroup P] [Module ℂ P] (ψ : M →ₗ[ℂ] N) (σ : Module.Dual ℂ P) (z : M ⊗[ℂ] P) :
      TensorProduct.rid ℂ N (σ.lTensor N (ψ.rTensor P z)) =
        ψ (TensorProduct.rid ℂ M (σ.lTensor M z)) := by
    induction z with
    | zero => simp
    | tmul m p => simp
    | add z z' h h' => simp only [map_add, h, h']
  rw [e₂, e₃, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul, e₄, e₅, e₆,
    hf a n' k₁ k₂, map_smul, smul_smul, smul_smul]
  have := ht₂ 0 v
  have := ht₂ 1 a
  have := ht₂ 2 (LabelSet.dual x)
  refine congrArg₂ (· • ·) ?_ rfl
  field_simp

end Core

end LevelVacua

end
