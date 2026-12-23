import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Moves

/-!
# Invariance of supercohomology cocycles under moves of the vertices
-/

namespace FurtherProofs.EmergentFermions

open StatementNotions StatementNotions.BitExpr Supercocycle Supersimplex

theorem stack_translate {ι : Type} (p : ι → ZMod 2) (x y : Supersimplex ι)
    (h : y.parity = x.parity) :
    stack (translate p x) (translate p y) (congrArg (fun γ a b => γ a b + (p a + p b)) h) =
      translate p (stack x y h) := by
  ext a b c : 4
  · rfl
  · rfl
  · rfl
  · simp only [stack, translate, twist_add]

theorem boundary_translate {ι : Type} (p : ι → ZMod 2) (γ s : ι → ι → ZMod 2) :
    boundary (fun a b => γ a b + (p a + p b)) s = translate p (boundary γ s) := by
  ext a b c : 4
  · rfl
  · rfl
  · simp only [boundary, translate, twist_add]
  · simp only [boundary, translate, twist_add]

variable {G V : Type} (act : ZMod 2 → G → V → V)

/-- A cocycle that moves of the vertices change by fermion parity alone. -/
structure IsInvariant (x : Supersimplex V) : Prop where
  pullback_act {κ : Type} (v : κ → V) (p : κ → ZMod 2) (g : G) :
    pullback (fun i => act (p i) g (v i)) x = translate p (pullback v x)

variable {act} {x y : Supersimplex V}

namespace IsInvariant

theorem parity (h : IsInvariant act x) (p q : ZMod 2) (g : G) (a b : V) :
    x.parity (act p g a) (act q g b) = x.parity a b + (p + q) :=
  congrArg (fun y => y.parity 0 1) (h.pullback_act ![a, b] ![p, q] g)

theorem majorana (h : IsInvariant act x) (p q r : ZMod 2) (g : G) (a b c : V) :
    x.majorana (act p g a) (act q g b) (act r g c) = x.majorana a b c :=
  congrArg (fun y => y.majorana 0 1 2) (h.pullback_act ![a, b, c] ![p, q, r] g)

theorem fermion (h : IsInvariant act x) (p q r s : ZMod 2) (g : G) (a b c d : V) :
    x.fermion (act p g a) (act q g b) (act r g c) (act s g d) = x.fermion a b c d :=
  congrArg (fun y => y.fermion 0 1 2 3) (h.pullback_act ![a, b, c, d] ![p, q, r, s] g)

theorem phase (h : IsInvariant act x) (p q r s t : ZMod 2) (g : G) (a b c d e : V) :
    x.phase (act p g a) (act q g b) (act r g c) (act s g d) (act t g e) = x.phase a b c d e :=
  congrArg (fun y => y.phase 0 1 2 3 4) (h.pullback_act ![a, b, c, d, e] ![p, q, r, s, t] g)

theorem stack (hx : IsInvariant act x) (hy : IsInvariant act y) (h : y.parity = x.parity) :
    IsInvariant act (stack x y h) := by
  refine ⟨fun v p g => ?_⟩
  have h' := congrArg (fun γ a b => γ (act (p a) g (v a)) (act (p b) g (v b))) h
  change Supersimplex.stack (pullback _ x) (pullback _ y) h' = _
  simp only [hx.pullback_act v p g, hy.pullback_act v p g]
  exact stack_translate p (pullback v x) (pullback v y)
    (congrArg (fun γ a b => γ (v a) (v b)) h)

theorem boundary {γ s : V → V → ZMod 2}
    (hγ : ∀ p q g a b, γ (act p g a) (act q g b) = γ a b + (p + q))
    (hs : ∀ p q g a b, s (act p g a) (act q g b) = s a b) : IsInvariant act (boundary γ s) := by
  refine ⟨fun v p g => ?_⟩
  change EmergentFermions.boundary (fun a b => γ (act (p a) g (v a)) (act (p b) g (v b)))
    (fun a b => s (act (p a) g (v a)) (act (p b) g (v b))) = _
  simp only [hγ, hs]
  exact boundary_translate p (fun a b => γ (v a) (v b)) fun a b => s (v a) (v b)

theorem gauge (hx : IsInvariant act x) {k : V → V → V → ZMod 2}
    (hk : ∀ p q r g a b c, k (act p g a) (act q g b) (act r g c) = k a b c) :
    IsInvariant act (gauge k 0 x) := by
  refine ⟨fun v p g => ?_⟩
  change Supersimplex.gauge (fun a b c => k (act (p a) g (v a)) (act (p b) g (v b))
    (act (p c) g (v c))) 0 (pullback _ x) = _
  simp only [hk, hx.pullback_act v p g]
  exact gauge_translate _ _ _ _

theorem rephase (hx : IsInvariant act x) {F : V → V → V → V → ℂˣ}
    (hF : ∀ p q r s g a b c d,
      F (act p g a) (act q g b) (act r g c) (act s g d) = F a b c d) :
    IsInvariant act (rephase F x) := by
  refine ⟨fun v p g => ?_⟩
  change EmergentFermions.rephase (fun a b c d => F (act (p a) g (v a)) (act (p b) g (v b))
    (act (p c) g (v c)) (act (p d) g (v d))) (pullback _ x) = _
  simp only [hF, hx.pullback_act v p g]
  rfl

theorem withParity (hx : IsInvariant act x) {γ : V → V → ZMod 2}
    (hγ : ∀ p q g a b, γ (act p g a) (act q g b) = γ a b + (p + q)) :
    IsInvariant act (withParity γ x) := by
  refine ⟨fun v p g => ?_⟩
  change Supersimplex.withParity (fun a b => γ (act (p a) g (v a)) (act (p b) g (v b)))
    (pullback _ x) = _
  simp only [hγ, hx.pullback_act v p g]
  exact withParity_translate _ _ _

theorem ofTwist {γ : V → V → ZMod 2}
    (hγ : ∀ p q g a b, γ (act p g a) (act q g b) = γ a b + (p + q)) :
    IsInvariant act (ofTwist γ) := by
  refine ⟨fun v p g => ?_⟩
  change StatementNotions.ofTwist (fun a b => γ (act (p a) g (v a)) (act (p b) g (v b))) = _
  simp only [hγ]
  exact Supersimplex.ext rfl (twist_add _ _) rfl rfl

end IsInvariant

end FurtherProofs.EmergentFermions
