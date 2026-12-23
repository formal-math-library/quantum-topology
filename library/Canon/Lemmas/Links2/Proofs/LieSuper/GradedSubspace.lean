/-
Lie superalgebras on graded subspaces.
-/
import Canon.Lemmas.LieSuper.OfSubmodule
import Canon.Published2.LieSuper.OfSuperalgebra

/-!
# Lie superalgebras on graded subspaces

The proofs have two ways to make a graded subspace a Lie superalgebra: with the supercommutator of
a superalgebra, and with any bilinear operation that satisfies the identities on the subspace.

## Main results

* `Published2.Links.LieSuper.ofSubmodule_eq`: the first is the subalgebra of the Lie superalgebra of
  the superalgebra.
* `Published2.Links.LieSuper.ofSubspace_eq_iff`: the second is the only Lie superalgebra on the
  subspace with these degrees and this bracket.
* `Published2.Links.LieSuper.ofSubspace_top_isIsomorphic`: every Lie superalgebra arises in the
  second way.
-/

open LieSuperalgebraB

namespace Published2.Links.LieSuper

variable {R : Type*} [CommRing R]

section OfSubmodule

variable {A : Type*} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
  (S : Submodule R A)

/-- A graded subspace closed under the supercommutator is a subalgebra of the Lie superalgebra of
the superalgebra, and the other way round. -/
theorem isSubalgebra_iff :
    Published2.LieSuper.IsSubalgebra (Published2.LieSuper.ofSuperalgebra 𝒜) S ↔
      S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1) ∧
        ∀ x ∈ S, ∀ y ∈ S, _root_.LieSuper.superCommutator 𝒜 x y ∈ S :=
  Iff.rfl

/-- The Lie superalgebra of the proofs on a graded subspace closed under the supercommutator is this
subspace as a subalgebra of the Lie superalgebra of the superalgebra. -/
theorem ofSubmodule_eq (hcl : ∀ x ∈ S, ∀ y ∈ S, _root_.LieSuper.superCommutator 𝒜 x y ∈ S)
    (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) :
    ofSubmodule 𝒜 S hcl hgr =
      Published2.LieSuper.subalgebra (Published2.LieSuper.ofSuperalgebra 𝒜) ⟨hgr, hcl⟩ :=
  rfl

end OfSubmodule

section OfSubspace

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Two Lie superalgebras on the same module are equal if their parts and their brackets are. -/
theorem superalgebra_ext {g g' : LieSuperalgebraB R M} (hp : g.part = g'.part)
    (hb : g.bracket = g'.bracket) : g = g' := by
  cases g
  cases g'
  cases hp
  cases hb
  rfl

/-- The Lie superalgebra that the proofs make of a subspace `S`, the submodules `p 0` and `p 1` and
the operation `b` is the only Lie superalgebra on `S` whose parts are the even and odd elements of
`S` and whose bracket is `b`. -/
theorem ofSubspace_eq_iff (p : ZMod 2 → Submodule R M) (b : M → M → M) (S : Submodule R M)
    (hadd_left : ∀ x x' y, b (x + x') y = b x y + b x' y)
    (hsmul_left : ∀ (c : R) x y, b (c • x) y = c • b x y)
    (hadd_right : ∀ x y y', b x (y + y') = b x y + b x y')
    (hsmul_right : ∀ (c : R) x y, b x (c • y) = c • b x y)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, b x y ∈ S) (hdisj : ∀ x, x ∈ p 0 → x ∈ p 1 → x = 0)
    (hgr : S ≤ (S ⊓ p 0) ⊔ (S ⊓ p 1))
    (hmem : ∀ (i j : ZMod 2) (x y : M), x ∈ S → y ∈ S → x ∈ p i → y ∈ p j → b x y ∈ p (i + j))
    (hskew : ∀ (i j : ZMod 2) (x y : M), x ∈ S → y ∈ S → x ∈ p i → y ∈ p j →
      b x y = -((-1 : R) ^ (i.val * j.val) • b y x))
    (hjac : ∀ (i j k : ZMod 2) (x y z : M), x ∈ S → y ∈ S → z ∈ S → x ∈ p i → y ∈ p j → z ∈ p k →
      (-1 : R) ^ (k.val * i.val) • b x (b y z) + (-1 : R) ^ (j.val * k.val) • b z (b x y) +
        (-1 : R) ^ (i.val * j.val) • b y (b z x) = 0)
    (g : LieSuperalgebraB R S) :
    g = ofSubspace p b S hadd_left hsmul_left hadd_right hsmul_right hcl hdisj hgr hmem hskew
        hjac ↔
      (∀ i x, x ∈ g.part i ↔ (x : M) ∈ p i) ∧ ∀ x y : S, (g.bracket x y : M) = b x y := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  · rintro ⟨hp, hb⟩
    exact superalgebra_ext (funext fun i => Submodule.ext (hp i))
      (LinearMap.ext₂ fun x y => Subtype.ext (hb x y))

/-- Every Lie superalgebra `g` on a module arises in this way: what the proofs make of the whole
module, with the parts and the bracket of `g`, is isomorphic to `g`. -/
theorem ofSubspace_top_isIsomorphic (g : LieSuperalgebraB R M) :
    (ofSubspace g.part (fun x y => g.bracket x y) ⊤ (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => Submodule.mem_top)
      (fun _ h0 h1 => Submodule.disjoint_def.1 g.isCompl.disjoint _ h0 h1)
      (by simp [g.isCompl.sup_eq_top]) (fun i j x y _ _ => g.bracket_mem i j x y)
      (fun i j x y _ _ => g.bracket_skew i j x y)
      (fun i j k x y z _ _ _ => g.jacobi i j k x y z)).IsIsomorphic g :=
  ⟨Submodule.topEquiv, fun _ _ h => h, fun _ _ => rfl⟩

end OfSubspace

end Published2.Links.LieSuper
