import Canon.Lemmas.HigherFusion.Ribbon.Strata.Identities
import Canon.Lemmas.HigherFusion.Ribbon.Strata.IsoSlide
import Canon.Lemmas.HigherFusion.Ribbon.Strata.ObjectSharp

/-!
# Chains of isomorphisms slide to copies of a bundle

The isomorphisms of bundles over the simplex slide to isomorphisms that are the same at all points
of the simplex, the ones of the fibres over the vertices.

## Main definitions

* `HigherFusion.Region.BundleChain.copies`: the copies of a bundle that isomorphisms of the fibres
  give.
* `HigherFusion.Region.BundleChain.straighten`: the slide.

## Main results

* `HigherFusion.Region.BundleChain.straighten_zero`,
  `HigherFusion.Region.BundleChain.straighten_one`: its ends.
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion.Region.BundleChain

open ParameterSpace (cube line IsSmooth)

variable {P Q : ParameterSpace} {q n : ℕ} (c : BundleChain P q n)

/-- The chain carried back to the fibres of the first bundle. -/
def toFirst : BundleChain P q n :=
  c.fibreConj (fun a j => (c.vertexIso 0 a j).symm) fun _ => rfl

/-- The isomorphisms become the identity over the vertices. -/
theorem isRigid_toFirst : c.toFirst.IsRigid := by
  refine c.isRigid_fibreConj_symm (fun a j => c.vertexIso 0 a j) (fun _ => rfl) fun a b j x hx => ?_
  have h := c.vertexMap_comp a 0 b j
  exact ⟨(congrArg (fun f => Map.ψ f x) h).symm,
    fun t => (congrArg (fun f => Map.frame f x t) h).symm⟩

/-- The copies that the isomorphisms of the fibres over the vertices give of a bundle with the first
fibres. -/
def copies (b : SimplexBundle P n) (h : b.fibre = (c.bundle 0).fibre) : BundleChain P q n :=
  (b.idChain q).fibreConj (fun a j => c.vertexIso 0 a j) fun _ => h

variable {κ : P.Point → ℝ} (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1)

/-- The slide of a chain to copies of a bundle. -/
def straighten : BundleChain P q n :=
  (c.toFirst.slide hκ h₀ h₁).fibreConj (fun a j => c.vertexIso 0 a j) fun _ => rfl

variable {c} in
/-- Equal chains carried along isomorphisms of the fibres are equal. -/
theorem fibreConj_congr {d d' : BundleChain P q n} (h : d = d') {D D' : Fin (q + 1) →
    Fin (n + 1) → Region P} (e : ∀ a j, D a j ≅ D' a j) (hd : ∀ a, (d.bundle a).fibre = D a) :
    d.fibreConj e hd = d'.fibreConj e (h ▸ hd) := by
  subst h
  rfl

/-- At time zero nothing has moved. -/
theorem straighten_zero (h : ∀ s, κ s = 0) : c.straighten hκ h₀ h₁ = c :=
  (fibreConj_congr (c.toFirst.slide_of_eq_zero hκ h₀ h₁ h) _ _).trans (c.fibreConj_symm _ _)

/-- A bundle of a chain, several times. -/
theorem select_const (a : Fin (q + 1)) (p : ℕ) :
    c.select (fun _ : Fin (p + 1) => a) = (c.bundle a).idChain p :=
  ext_of_mem rfl fun d _ j x hx =>
    have h := c.refl a j x hx
    have h' := ((c.bundle a).idChain p).refl d j x hx
    ⟨h.1.trans h'.1.symm, funext fun t => (h.2 t).trans (h'.2 t).symm⟩

/-- At time one the chain consists of copies of a bundle. -/
theorem straighten_one (h : ∀ s, κ s = 1) :
    c.straighten hκ h₀ h₁ = c.copies (c.toFirst.bundle 0) rfl :=
  fibreConj_congr ((c.toFirst.slide_of_eq_one hκ h₀ h₁ h c.isRigid_toFirst).trans
    (c.toFirst.select_const 0 q)) _ _

/-- Carrying chains along isomorphisms of the fibres is natural in the parameters. -/
theorem fibreConj_pull {D D' : Fin (q + 1) → Fin (n + 1) → Region P} (e : ∀ a j, D a j ≅ D' a j)
    (h : ∀ a, (c.bundle a).fibre = D a) {g : Q.Point → P.Point} (hg : IsSmooth g) :
    (c.fibreConj e h).pull g hg = (c.pull g hg).fibreConj (fun a j => pullIso (e a j) g hg)
      fun a => congrArg (fun D j => (D j).pull g) (h a) :=
  rfl

/-- The slide is natural in the parameters. -/
theorem straighten_pull {g : Q.Point → P.Point} (hg : IsSmooth g) :
    (c.straighten hκ h₀ h₁).pull g hg = (c.pull g hg).straighten (κ := fun s => κ (g s))
      (hκ.comp hg) (fun _ => h₀ _) fun _ => h₁ _ :=
  (fibreConj_pull _ _ _ hg).trans
    (fibreConj_congr (c.toFirst.slide_pull hκ h₀ h₁ hg)
      (fun a j => pullIso (c.vertexIso 0 a j) g hg) _)

end HigherFusion.Region.BundleChain

end
