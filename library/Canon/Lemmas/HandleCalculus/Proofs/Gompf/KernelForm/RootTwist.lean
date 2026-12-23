import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.TurnSystem

/-!
# The system of a turn cochain on a space with a square root

Let `c` be a cochain that counts the turns about a set `P` and whose coboundary is the cup product
of the winding cochains of two maps `u` and `v` to the circle. On a space over the complement of `P`
on which `v` has a square root there is a system of rank one over any commutative ring with two
units `t` and `s`.

## Main definitions

* `HandleCalculus.Gompf.IsTurnCochain.rootTwist`: the system.
* `HandleCalculus.Gompf.IsTurnCochain.rootDeck`: its map that exchanges the roots.

## Main results

* `HandleCalculus.Gompf.IsTurnCochain.rootTwist_mapRing_eq_inv`: an involution of the ring turns the
  system into its inverse.
* `HandleCalculus.Gompf.IsTurnCochain.rootTwist_val`: its unit along a small circle about `P`.
-/

open Canon Canon.EdgeTwist Set Topology

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R R' : Type} [CommRing R]
  [CommRing R']

/-- Cochains with anticommuting monodromies are pulled back to such cochains. -/
theorem IsAnticommuting.comap {ξ η : SingularSimplex Y 1 → ℤ} {c : SingularSimplex Y 1 → ZMod 2}
    (h : IsAnticommuting ξ η c) (q : C(X, Y)) :
    IsAnticommuting (fun e => ξ (q.comp e)) (fun e => η (q.comp e)) fun e => c (q.comp e) :=
  ⟨fun σ => h.left_face (q.comp σ), fun σ => h.right_face (q.comp σ),
    fun σ => h.sign_face (q.comp σ)⟩

/-- A map that a self-map of the source keeps has the same values on the images of a simplex. -/
theorem comp_comp_eq {q : C(X, Y)} {d : C(X, X)} (hq : ∀ x, q (d x) = q x) {k : ℕ}
    (e : SingularSimplex X k) : q.comp (d.comp e) = q.comp e :=
  ContinuousMap.ext fun _ => hq _

variable {P V : Set Y} {u v : C(V, Circle)} {c : SingularSimplex Y 1 → ZMod 2}

namespace IsTurnCochain

variable (h : IsTurnCochain P u v 1 c) {q : C(X, ↥(V \ P))} {w : C(X, Circle)}
  (hw : ∀ x, w x ^ 2 = v ⟨q x, (q x).2.1⟩) (t s : Rˣ)

/-- **The system of rank one** on a space over the complement of `P` with a square root. -/
def rootTwist : EdgeTwist X R :=
  coverTwist (h.isAnticommuting.comap q) (κ := fun x => rootSheet (w x))
    (isSheetLabel_rootSheet (v := (v.comp (.inclusion sdiff_subset)).comp q) hw) t s

/-- A ring homomorphism changes the units of the system. -/
theorem rootTwist_mapRing (ψ : R →+* R') : (h.rootTwist hw t s).mapRing ψ =
    h.rootTwist hw (Units.map (ψ : R →* R') t) (Units.map (ψ : R →* R') s) :=
  coverTwist_mapRing _ _ t s ψ

/-- The inverse system has the inverse units. -/
theorem rootTwist_inv : (h.rootTwist hw t s).inv = h.rootTwist hw t⁻¹ s⁻¹ :=
  coverTwist_inv _ _ t s

/-- An involution of the ring with `t ↦ t⁻¹` and `s ↦ s⁻¹` turns the system into its inverse. -/
theorem rootTwist_mapRing_eq_inv {τ : R →+* R} {t s : Rˣ} (ht : τ t = (t⁻¹ : Rˣ))
    (hs : τ s = (s⁻¹ : Rˣ)) : (h.rootTwist hw t s).mapRing τ = (h.rootTwist hw t s).inv := by
  rw [rootTwist_mapRing, rootTwist_inv]
  exact congrArg₂ _ (Units.ext ht) (Units.ext hs)

/-- **Along a small circle about `P` the system has the unit `-1`.** -/
theorem rootTwist_val {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : E × ℂ → Y}
    (hj : IsOpenEmbedding j) (hV : range j ⊆ V) (hP : ∀ p, j p ∈ P ↔ p.2 = 0)
    {γ : SingularSimplex X 1} (hγ : γ (simplexVertex 1) = γ (simplexVertex 0)) {p : E × ℂ}
    (hγj : ∀ a, (q (γ a) : Y) = j (p.1, p.2 * Circle.exp (2 * Real.pi * a 1))) :
    (h.rootTwist hw t s).val γ = -1 := by
  let j' : C(E × ℂ, V) := ⟨fun p => ⟨j p, hV ⟨p, rfl⟩⟩, hj.continuous.subtype_mk _⟩
  have h1 : Continuous fun a : ClosedSimplex 1 => (a 1 : ℝ) :=
    (continuous_apply 1).comp continuous_subtype_val
  let e : SingularSimplex (E × ℂ) 1 :=
    ⟨fun a => (p.1, p.2 * Circle.exp (2 * Real.pi * a 1)), continuous_const.prodMk <|
      continuous_const.mul <| continuous_subtype_val.comp <|
        Circle.exp.continuous.comp (continuous_const.mul h1)⟩
  have he : (ContinuousMap.inclusion sdiff_subset).comp (q.comp γ) = j'.comp e :=
    ContinuousMap.ext fun a => Subtype.ext (hγj a)
  have he1 : e (simplexVertex 1) = e (simplexVertex 0) := by
    refine Prod.ext rfl (congrArg (fun z : Circle => p.2 * (z : ℂ)) ?_)
    simp [simplexVertex]
  have hz : ∀ b : C(V, Circle), winding (b.comp (.inclusion sdiff_subset)) (q.comp γ) = 0 :=
    fun b => (congrArg (winding b) he).trans (winding_eq_zero (b.comp j') he1)
  refine (coverTwist_val_of_eq_zero _ _ t s hγ (hz u) (hz v)).trans ?_
  exact (congrArg (signUnit R) (h.eq_one hj hV hP hγj)).trans signUnit_one

/-- **The map that exchanges the roots**, over a ring homomorphism with `t ↦ -t` and `s ↦ s`. -/
def rootDeck {t s : Rˣ} {σ : R →+* R} (ht : σ t = -t) (hs : σ s = s) {d : C(X, X)}
    (hq : ∀ x, q (d x) = q x) (hd : ∀ x, w (d x) = -w x) :
    SystemMap (h.rootTwist hw t s) (h.rootTwist hw t s) σ :=
  coverDeckMap _ _ ht hs (d := d) (fun e => congrArg _ (comp_comp_eq hq e))
    (fun e => congrArg _ (comp_comp_eq hq e))
    (fun e => congrArg (fun e => c ((subtypeInclusion _).comp e)) (comp_comp_eq hq e))
    fun x => (congrArg rootSheet (hd x)).trans (rootSheet_neg _)

end IsTurnCochain

end HandleCalculus.Gompf
