import Canon.Lemmas.HigherFusion.Ribbon.Links.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Bundles over the simplex whose link maps are fibre bundles over the walls

The link maps of a constructible bundle over the simplex are fibre bundles over the walls of the
strata, and over the open faces of the simplex.

## Main definitions

* `HigherFusion.Region.SimplexBundle.IsConstructible`: this condition on all members of a family of
  bundles over the simplex.

## Main results

* `HigherFusion.Region.SimplexBundle.IsConstructible.pull`,
  `HigherFusion.Region.SimplexBundle.IsConstructible.reindex`: operators keep it.
-/

open Filter Set Topology

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube IsSmooth)

variable {P Q : ParameterSpace} {m n : ℕ}

/-- The condition at all points of the open part `U` of a framed map, for the points whose
parameters are related. -/
def IsCleanOver (r : P.Point → P.Point → Prop) (W U : Set P.Space) (ψ : P.Space → Fin 3 → ℝ)
    (A : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ x ∈ U, IsClean {y ∈ U | r y.2 x.2} W ψ (A x 0) x

/-- The condition on a family gives that on restrictions of families along maps of the parameters
which respect the relations. -/
theorem IsCleanOver.pull {r : P.Point → P.Point → Prop} {r' : Q.Point → Q.Point → Prop}
    {W U : Set P.Space} {W' U' : Set Q.Space} {ψ : P.Space → Fin 3 → ℝ} {ψ' : Q.Space → Fin 3 → ℝ}
    {A : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    {A' : Q.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsCleanOver r W U ψ A) {θ : Q.Point → P.Point} (hθ : IsSmooth θ)
    (hU : ∀ x ∈ U', (x.1, θ x.2) ∈ U)
    (hr : ∀ x ∈ U', ∀ y ∈ U', r' y.2 x.2 → r (θ y.2) (θ x.2))
    (hW : ∀ x ∈ U', x ∈ W' ↔ (x.1, θ x.2) ∈ W) (hψ : ∀ x ∈ U', ψ' x = ψ (x.1, θ x.2))
    (hA : ∀ x ∈ U', A' x 0 = A (x.1, θ x.2) 0) (hr' : ∀ s, r' s s) :
    IsCleanOver r' W' U' ψ' A' := by
  intro x hx
  have h' : IsClean {y ∈ U' | r' y.2 x.2} _ _ _ x :=
    IsClean.pull (X := {y ∈ U | r y.2 (θ x.2)}) hθ
      (fun y hy => ⟨hU y hy.1, hr x hx y hy.1 hy.2⟩) (h _ (hU x hx))
  refine h'.congr ⟨hx, hr' _⟩ rfl (hW x hx).symm ?_ fun v => ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hψ y hy.1]
  · rw [hA x hx]
    exact ⟨rfl, rfl⟩

variable {r : P.Point → P.Point → Prop} {R K N : Region P}
  {U V : Set P.Space} {ψ φ : P.Space → Fin 3 → ℝ}
  {A B : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- The condition on two framed maps gives that on their composite. -/
theorem IsCleanOver.comp (hf : IsFramedMap R K U ψ A) {K' : Region P}
    (hg : IsFramedMap K' N V φ B) (cf : IsCleanOver r R.wall U ψ A)
    (cg : IsCleanOver r K.wall V φ B) (hK : K.wall = K'.wall := by rfl) :
    IsCleanOver r R.wall {x ∈ U | (ψ x, x.2) ∈ V} (fun x => φ (ψ x, x.2))
      fun x t => B (ψ x, x.2) t * A x t := fun x hx =>
  IsClean.comp (S := {s | r s x.2}) hf hg hx.1 hx.2 (cf x hx.1) (cg _ hx.2) hK

/-- Two points of a product with a cube have the same parameter, and lie over the same open face of
the cube. -/
def SameFace {j : ℕ} (s t : (P.prod (cube j)).Point) : Prop :=
  s.1 = t.1 ∧ ∀ k, s.2 k = 0 ↔ t.2 k = 0

/-- The link maps of all members of a family of bundles over the simplex are fibre bundles over the
walls, over the open faces of the simplex. -/
def SimplexBundle.IsConstructible (b : SimplexBundle P n) : Prop :=
  ∀ (i j : Fin (n + 1)) (h : i ≤ j), IsCleanOver SameFace ((b.fibre j).pull Prod.fst).wall
    (b.U j ∩ {x | x.2.2 ∈ face i j}) (b.link i j h) (b.frame i j h)

namespace SimplexBundle.IsConstructible

/-- The condition is natural in the parameters. -/
theorem pull {b : SimplexBundle Q n} (hb : b.IsConstructible) (g : P.Point → Q.Point)
    (hg : IsSmooth g) : (b.pull g hg).IsConstructible := fun i j h =>
  (hb i j h).pull (θ := Prod.map g id) (ContDiff.prodMap hg contDiff_id) (fun _ hx => hx)
    (fun _ _ _ _ h => ⟨congrArg g h.1, h.2⟩) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ => ⟨rfl, fun _ => Iff.rfl⟩

/-- The condition is natural in the simplex. -/
theorem reindex {b : SimplexBundle P n} (hb : b.IsConstructible)
    (θ : Fin (m + 1) →o Fin (n + 1)) : (b.reindex θ).IsConstructible := fun i j h => by
  have hx' {x} (hx : x ∈ (b.reindex θ).U j ∩ {x | x.2.2 ∈ face i j}) : x ∈ b.reindexSet θ i j :=
    ⟨hx.2, hx.1.2⟩
  refine (hb (θ i) (θ j) (θ.monotone h)).pull (θ := Prod.map _root_.id (unzipMap θ j))
    (isSmooth_unzipPoint θ j) (fun x hx => ⟨hx.1.2, unzipMap_mem_face θ h hx.2⟩)
      (fun x hx y hy h => ⟨h.1, fun k => ?_⟩) (fun _ _ => Iff.rfl)
        (fun x hx => (b.reindex_of_mem θ h (hx' hx)).1)
          (fun x hx => congrFun (b.reindex_of_mem θ h (hx' hx)).2 0)
            fun _ => ⟨rfl, fun _ => Iff.rfl⟩
  simp only [Prod.map_snd, unzipMap, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  refine exists_congr fun l => ?_
  split_ifs
  exacts [h.2 l, Iff.rfl]

end SimplexBundle.IsConstructible

end HigherFusion.Region

end
