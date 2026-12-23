/-
Framed tangles and new vertices are combinations of layered A2 webs.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersSnake
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersSquare
import Canon.Lemmas.FurtherTheorems.SLnInjective.PutInduction

/-!
# Framed tangles are combinations of planar webs

In a linear category with framed tangles and vertices every framed tangle and every new vertex is a
linear combination of layered webs: a crossing is one of two strands or arcs and a web with two
vertices.

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.map_mem_span_run`: framed tangles.
* `FurtherTheorems.SLnInjective.WebFunctor.create_mem_span_run`: new vertices.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective.WebFunctor

variable {r s t : List Bool}
variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- Composites of combinations of layered webs. -/
theorem comp_mem_span_run {f : F.obj s ⟶ F.obj t} {g : F.obj t ⟶ F.obj r}
    (hf : f ∈ Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}))
    (hg : g ∈ Submodule.span R ((fun l => F.run l r t) '' {l | exec r l = some t})) :
    f ≫ g ∈ Submodule.span R ((fun l => F.run l r s) '' {l | exec r l = some s}) := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, hl, rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l', hl', rfl⟩ := h
      exact Submodule.subset_span ⟨l' ++ l, (exec_append r l' l).trans
        ((congrArg (Option.bind · fun t => exec t l) hl').trans hl), F.append_run hl'⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simpa using add_mem h₁ h₂
    | smul c _ _ h => simpa using Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa using add_mem h₁ h₂
  | smul c _ _ h => simpa using Submodule.smul_mem _ c h

/-- **Framed tangles are combinations of layered webs.** -/
theorem map_mem_span_run (f : FT.of s ⟶ FT.of t) :
    F.map f ∈ Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}) := by
  have hid (s : List Bool) :
      𝟙 (F.obj s) ∈ Submodule.span R ((fun l => F.run l s s) '' {l | exec s l = some s}) :=
    Submodule.subset_span ⟨[], rfl, F.nil_run s⟩
  have hcup {s t : List Bool} (a b : List Bool) (x : Bool) (hs : s = a ++ [] ++ b)
      (ht : t = a ++ [x, !x] ++ b) : F.map (put (cupOf x) a b hs ht) ∈
        Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}) :=
    Submodule.subset_span ⟨[(a.length, .cap x)],
      (exec_cons_eq (.cap x) [] rfl ht).trans (congrArg some hs.symm), F.cap_run x a b hs ht⟩
  have hcap {s t : List Bool} (a b : List Bool) (x : Bool) (hs : s = a ++ [x, !x] ++ b)
      (ht : t = a ++ [] ++ b) : F.map (put (capOf x) a b hs ht) ∈
        Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}) :=
    Submodule.subset_span ⟨[(a.length, .cup x)],
      (exec_cons_eq (.cup x) [] rfl ht).trans (congrArg some hs.symm), F.cup_run x a b hs ht⟩
  have key {s t : List Bool} {l : List Layer} (h : exec t l = some s) (c d : Rˣ)
      {f g : F.obj s ⟶ F.obj t}
      (hf : f ∈ Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}))
      (hl : F.run l t s = (-(c : R)) • (f + (-(d : R)) • g)) :
      g ∈ Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}) := by
    have h₁ : (-(c : R)) • (f + (-(d : R)) • g) ∈
        Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}) :=
      hl ▸ Submodule.subset_span ⟨l, h, rfl⟩
    rwa [Submodule.smul_mem_iff_of_isUnit _ c.isUnit.neg, Submodule.add_mem_iff_right _ hf,
      Submodule.smul_mem_iff_of_isUnit _ d.isUnit.neg] at h₁
  have hsame {s : List Bool} (a b : List Bool) (x : Bool) (hs : s = a ++ [x, x] ++ b) :
      exec s (join a.length x ++ fork a.length x) = some s := by
    have h₁ : exec [x, x] (join 0 x ++ fork 0 x) = some [x, x] := by cases x <;> rfl
    rw [hs]
    simpa [shift, join, fork] using exec_shift h₁ a b
  have hnot {s t : List Bool} (a b : List Bool) (x : Bool) (hs : s = a ++ [x, !x] ++ b)
      (ht : t = a ++ [!x, x] ++ b) : exec t (hPiece a.length x) = some s := by
    have h₁ : exec [!x, x] (hPiece 0 x) = some [x, !x] := by cases x <;> rfl
    rw [hs, ht]
    simpa [shift_hPiece] using exec_shift h₁ a b
  refine put_induction (P := fun {s t} f => F.map f ∈
    Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s})) (fun s => ?_)
    (fun f g hf hg => ?_) hcup hcap (fun {s t} a b x y hs ht => ?_)
    (fun {s t} a b x y hs ht => ?_) f
  · rw [F.map_id]
    exact hid s
  · rw [F.map_comp]
    exact F.comp_mem_span_run hf hg
  · by_cases h : y = x
    · subst h
      obtain rfl := hs.trans ht.symm
      exact key (hsame a b y hs) _ _ (hid _) (F.joinFork_run a b y hs)
    · obtain rfl : y = !x := Bool.eq_not.2 h
      exact key (hnot a b x hs ht) _ _ (F.comp_mem_span_run (hcap a b x hs rfl)
        (hcup a b (!x) rfl (by simpa using ht))) (F.hPiece_front_run a b x ht hs rfl _)
  · by_cases h : y = x
    · subst h
      obtain rfl := hs.trans ht.symm
      exact key (hsame a b y hs) _ _ (hid _) (F.joinFork_back_run a b y hs)
    · obtain rfl : x = !y := Bool.eq_not.2 (Ne.symm h)
      exact key (hnot a b y hs ht) _ _ (F.comp_mem_span_run (hcap a b y hs rfl)
        (hcup a b (!y) rfl (by simpa using ht))) (F.hPiece_run a b y ht hs rfl _)

/-- **New vertices are combinations of layered webs.** -/
theorem create_mem_span_run (x : Bool) (h : t = s ++ [x, x, x]) :
    F.create x h ∈ Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}) := by
  have h' : t ++ [!x, !x, !x] = t ++ (Kind.vert (!x)).cod ++ [] := by simp [Kind.cod]
  have h₁ {m : List Bool} (e : t ++ [!x, !x, !x] = m) (h₂ : m = t ++ [!x, !x, !x]) :
      F.map (eqToHom (congrArg FT.of e)) ≫ F.absorb (!x) h₂ = F.absorb (!x) rfl := by
    subst e
    rw [eqToHom_refl, F.map_id, Category.id_comp]
  rw [← F.threeCups_comp_absorb x h rfl]
  refine F.comp_mem_span_run (F.map_mem_span_run _) (Submodule.subset_span
    ⟨[(t.length, .vert (!x))], ?_, ?_⟩)
  · exact (exec_cons_eq (.vert (!x)) [] rfl (by simp [Kind.dom])).trans (congrArg some h'.symm)
  · refine (F.single_run (.vert (!x)) rfl h' (by simp [Kind.dom])).trans
      (Eq.trans (congrArg (F.map · ≫ _) ?_) (h₁ (by simp) (by simp)))
    rw [front_nil _ (by simp), put_of_eq (by simp)]

end FurtherTheorems.SLnInjective.WebFunctor
