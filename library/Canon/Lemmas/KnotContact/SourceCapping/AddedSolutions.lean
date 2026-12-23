/-
Framings of a map that has another one as a part and finitely many solutions more.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockBorder
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Maps with added solutions

Let the unknowns and the right-hand sides of a map `D` be part of those of a map `D'`, and let
values `e` on the larger unknowns tell the further solutions apart: every right-hand side is, up to
one of the smaller map, the image of an unknown with given values `e`, and an unknown on which `e`
vanishes belongs to the smaller map as soon as its image does.  Then a framing of `D`, followed by
the equations `e`, frames `D'`.

## Main definitions

* `KnotContact.HasAddedSolutions`: the map `D'` has the solutions of `D` and further ones.
* `KnotContact.addValues`: a border followed by the equations `e`.

## Main results

* `KnotContact.HasAddedSolutions.isFraming`: framings.
-/

open Set SingularInstanton

noncomputable section

namespace KnotContact

open FarFloer.Signs (carryBorder)

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

/-- The map `D'` has the unknowns and the right-hand sides of `D`, included by `i` and `j`, and
further solutions, which the values `e` tell apart. -/
structure HasAddedSolutions (D : U → T) (D' : U' → T') (U0 : Submodule ℝ U) (T0 : Submodule ℝ T)
    (U0' : Submodule ℝ U') (T0' : Submodule ℝ T') (i : U →ₗ[ℝ] U') (j : T →ₗ[ℝ] T') {k : ℕ}
    (e : U' →ₗ[ℝ] (Fin k → ℝ)) : Prop where
  isLinearMap : IsLinearMap ℝ fun u : U0' => D' u
  incl_mem : ∀ u ∈ U0, i u ∈ U0'
  inclTarget_mem : ∀ f ∈ T0, j f ∈ T0'
  map_incl : ∀ u ∈ U0, D' (i u) = j (D u)
  value_incl : ∀ u ∈ U0, e (i u) = 0
  exists_rest : ∀ f ∈ T0', ∀ y, ∃ w ∈ U0', e w = y ∧ ∃ g ∈ T0, f = D' w + j g
  exists_incl : ∀ w ∈ U0', e w = 0 → ∀ g ∈ T0, D' w = j g → ∃ u ∈ U0, i u = w ∧ D u = g

/-- A matrix with `k` zero rows added at the end. -/
def addRows {μ ν : ℕ} (k : ℕ) (M : Matrix (Fin ν) (Fin μ) ℝ) : Matrix (Fin (ν + k)) (Fin μ) ℝ :=
  Matrix.of fun l l' => Fin.addCases (fun l => M l l') (fun _ => 0) l

/-- The border `b` followed by the equations `e`. -/
def addValues {k : ℕ} (b : Border U T) (e : U → Fin k → ℝ) : Border U T :=
  ⟨b.m, b.n + k, b.ψ, fun u => Fin.append (b.Q u) (e u), addRows k b.M⟩

omit [AddCommGroup U] [Module ℝ U] in
/-- The map extended by a border that is followed by the equations `e`. -/
theorem extend_addValues {k μ ν : ℕ} (D : U → T) (ψ : Fin μ → T) (Q : U → Fin ν → ℝ)
    (M : Matrix (Fin ν) (Fin μ) ℝ) (e : U → Fin k → ℝ) (x : U × (Fin μ → ℝ)) :
    Border.extend D ψ (fun u => Fin.append (Q u) (e u)) (addRows k M) x =
      ((Border.extend D ψ Q M x).1, Fin.append (Border.extend D ψ Q M x).2 (e x.1)) := by
  refine Prod.ext rfl (funext fun l => ?_)
  induction l using Fin.addCases <;> simp [Border.extend, addRows, Matrix.mulVec, dotProduct]

namespace HasAddedSolutions

variable {D : U → T} {D' : U' → T'} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
  {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {i : U →ₗ[ℝ] U'} {j : T →ₗ[ℝ] T'} {k : ℕ}
  {e : U' →ₗ[ℝ] (Fin k → ℝ)} (h : HasAddedSolutions D D' U0 T0 U0' T0' i j e)
include h

/-- The extended equation of the larger map has one solution: that of the smaller map for the rest
of the right-hand side, included, and the unknown that leaves this rest. -/
theorem existsUnique_extend_eq {μ ν : ℕ} {ψ : Fin μ → T} {Q : U → Fin ν → ℝ}
    {M : Matrix (Fin ν) (Fin μ) ℝ} {q : U' → Fin ν → ℝ}
    (H : Border.IsUniquelySolvable D U0 T0 ψ Q M) (hq : ∀ u ∈ U0, q (i u) = Q u)
    (hadd : ∀ u ∈ U0', ∀ v ∈ U0', q (u + v) = q u + q v)
    {w : U'} (hw : w ∈ U0') {g : T} (hg : g ∈ T0) (y : Fin ν → ℝ) :
    ∃! x : U' × (Fin μ → ℝ), x.1 ∈ U0' ∧ Border.extend D' (fun l => j (ψ l))
      (fun u => Fin.append (q u) (e u)) (addRows k M) x =
        (D' w + j g, Fin.append (q w + y) (e w)) := by
  obtain ⟨x, ⟨hx, hxe⟩, hun⟩ := H.existsUnique g hg y
  have hj (p : Fin μ → ℝ) : ∑ l, p l • j (ψ l) = j (∑ l, p l • ψ l) := by simp
  have hD (u v : U') (hu : u ∈ U0') (hv : v ∈ U0') : D' (u + v) = D' u + D' v :=
    h.isLinearMap.map_add ⟨u, hu⟩ ⟨v, hv⟩
  have hiu (u : U) (hu : u ∈ U0) : D' (i u + w) = j (D u) + D' w ∧ q (i u + w) = Q u + q w ∧
      e (i u + w) = e w := by
    rw [hD _ _ (h.incl_mem _ hu) hw, h.map_incl _ hu, hadd _ (h.incl_mem _ hu) _ hw, hq _ hu,
      map_add, h.value_incl _ hu, zero_add]
    exact ⟨rfl, rfl, rfl⟩
  have key (u : U) (hu : u ∈ U0) (p : Fin μ → ℝ) : Border.extend D' (fun l => j (ψ l))
      (fun u => Fin.append (q u) (e u)) (addRows k M) (i u + w, p) =
        (D' w + j (Border.extend D ψ Q M (u, p)).1,
          Fin.append (q w + (Border.extend D ψ Q M (u, p)).2) (e w)) := by
    obtain ⟨e1, e2, e3⟩ := hiu u hu
    rw [extend_addValues]
    refine Prod.ext ?_ ?_
    · show D' (i u + w) + ∑ l, p l • j (ψ l) = D' w + j (D u + ∑ l, p l • ψ l)
      rw [e1, hj, map_add]
      abel
    · show Fin.append (q (i u + w) + M.mulVec p) (e (i u + w)) =
        Fin.append (q w + (Q u + M.mulVec p)) (e w)
      rw [e2, e3, add_comm (Q u), add_assoc]
  refine ⟨(i x.1 + w, x.2), ⟨U0'.add_mem (h.incl_mem _ hx) hw, by
    rw [key _ hx, Prod.mk.eta, hxe]⟩, fun x' hx' => ?_⟩
  obtain ⟨v, p⟩ := x'
  obtain ⟨hv, hve⟩ := hx'
  rw [extend_addValues] at hve
  have e1 : D' v + ∑ l, p l • j (ψ l) = D' w + j g := congrArg Prod.fst hve
  have e2 : Fin.append (q v + M.mulVec p) (e v) = Fin.append (q w + y) (e w) :=
    congrArg Prod.snd hve
  have e3 : e v = e w := funext fun l => by simpa using congrFun e2 (Fin.natAdd ν l)
  have e4 : q v + M.mulVec p = q w + y := funext fun l => by
    simpa using congrFun e2 (Fin.castAdd k l)
  have hvw := U0'.sub_mem hv hw
  have e5 := hD _ _ hvw hw
  rw [sub_add_cancel] at e5
  obtain ⟨u, hu, hui, hDu⟩ := h.exists_incl (v - w) hvw (by rw [map_sub, e3, sub_self])
    (g - ∑ l, p l • ψ l) (T0.sub_mem hg (T0.sum_mem fun l _ => T0.smul_mem _ (H.mem l)))
    (by rw [map_sub, ← hj, eq_sub_of_add_eq e5.symm, eq_sub_of_add_eq e1]; abel)
  obtain rfl : v = i u + w := by rw [hui, sub_add_cancel]
  rw [← hun (u, p) ⟨hu, Prod.ext (by simp [Border.extend, hDu]) (by
    rw [(hiu u hu).2.1] at e4
    show Q u + M.mulVec p = y
    have e6 : q w + (Q u + M.mulVec p) = q w + y := by rw [← e4]; abel
    exact add_left_cancel e6)⟩]

variable {Q0 : Set (U → ℝ)} {Q0' : Set (U' → ℝ)} {r : U' →ₗ[ℝ] U}
  (hQ : ∀ l ∈ Q0, IsLinearMap ℝ l ∧ (fun u => l (r u)) ∈ Q0' ∧ ∀ u ∈ U0, l (r (i u)) = l u)
  (he : ∀ l, (fun u => e u l) ∈ Q0')
include hQ he

/-- **A framing followed by the values** is a framing of the larger map. -/
theorem isFraming {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) :
    (addValues (carryBorder j r b) e).IsFraming D' U0' T0' Q0' := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hadd (u v : U') : Q (r (u + v)) = Q (r u) + Q (r v) := funext fun l => by
    rw [map_add]
    exact (hQ _ (h2 l)).1.map_add _ _
  have hsmul (c : ℝ) (u : U') : Q (r (c • u)) = c • Q (r u) := funext fun l => by
    rw [map_smul]
    exact (hQ _ (h2 l)).1.map_smul _ _
  refine ⟨fun l => h.inclTarget_mem _ (h1 l), fun l => ?_, fun u _ v _ => ?_, fun c u _ => ?_,
    fun f hf y => ?_⟩
  · change Fin (n + k) at l
    change (fun u => Fin.append (Q (r u)) (e u) l) ∈ Q0'
    induction l using Fin.addCases with
    | left l => simpa only [Fin.append_left] using show (fun u => Q (r u) l) ∈ Q0' from
        (hQ _ (h2 l)).2.1
    | right l => simpa only [Fin.append_right] using he l
  · change Fin.append (Q (r (u + v))) (e (u + v)) = Fin.append (Q (r u)) (e u) +
      Fin.append (Q (r v)) (e v)
    rw [hadd, map_add]
    funext l
    induction l using Fin.addCases <;> simp
  · change Fin.append (Q (r (c • u))) (e (c • u)) = c • Fin.append (Q (r u)) (e u)
    rw [hsmul, map_smul]
    funext l
    induction l using Fin.addCases <;> simp
  · change Fin (n + k) → ℝ at y
    obtain ⟨w, hw, hwy, g, hg, rfl⟩ := h.exists_rest f hf fun l => y (Fin.natAdd n l)
    have key := h.existsUnique_extend_eq (M := M) ⟨h1, ⟨fun u v => h3 u u.2 v v.2,
      fun c u => h4 c u u.2⟩, h5⟩ (q := fun u => Q (r u))
      (fun u hu => funext fun l => (hQ _ (h2 l)).2.2 u hu) (fun u _ v _ => hadd u v) hw hg
      ((fun l => y (Fin.castAdd k l)) - Q (r w))
    rw [add_sub_cancel, hwy, Fin.append_castAdd_natAdd] at key
    exact key

end HasAddedSolutions

end KnotContact

end
