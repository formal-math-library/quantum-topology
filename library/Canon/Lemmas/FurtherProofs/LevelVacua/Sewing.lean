/-
The sewing of covariantly constant sections of vacua along plumbed curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.Lemmas.FurtherProofs.LevelVacua.SectionSpace

/-!
# Sewing of vacua

Near a node the vacua of the plumbed curves are sums over the weights `μ` of the vacua with `μ`
and `μ†` at the two branches, each summed against the sewing elements of the pair of modules:
`Φ_t(u) = h(t) ∑ t ^ (Δ μ + d) Ψ_μ(u ⊗ γ μ d)`.  The function `h`, with `h(0) = 1`, compares the
frames of the abelian vacua and is the same for all labels and sections.

## Main definitions

* `LevelVacua.IsSewingElements`: the sewing elements of two modules.
* `LevelVacua.sewnTerm`: a term of the sewn series of forms.
* `LevelVacua.IsSewing`: glueing isomorphisms which are sewing.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT LieAlgebra ModularFunctor FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData}

variable (D) in
/-- **Sewing elements** of the modules of two weights: a sequence `γ` in their tensor product,
zero in negative degree and not in degree zero, with `γ d` of energy `Δ + d` in the first factor,
such that the mode `n` on the first factor of `γ (d + n)` and the mode `-n` on the second of `γ d`
cancel.  This is the inverse, degree by degree, of an invariant pairing of the modules. -/
def IsSewingElements (w w' : D.Label) (γ : ℤ → D.module w ⊗[ℂ] D.module w') : Prop :=
  (∀ d < 0, γ d = 0) ∧ γ 0 ≠ 0 ∧
    (∀ d, (sugawaraOperator D w 0).rTensor (D.module w') (γ d) =
      ((D.conformalWeight w : ℂ) + d) • γ d) ∧
    ∀ n d x, (AffineLaurent.modeMap (D.rep w) n x).rTensor (D.module w') (γ (d + n)) +
      (AffineLaurent.modeMap (D.rep w') (-n) x).lTensor (D.module w) (γ d) = 0

/-- A family of sewing elements, one sequence for each label `μ`, of the modules of `μ` and
`μ̂`. -/
abbrev SewingFamily (D : LevelData) : Type :=
  ∀ a : D.Label, ℤ → D.module a ⊗[ℂ] D.module (LabelSet.dual a)

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The tensor `γ μ d` put at `p` and `q` into the pure tensor of `u`, for the labels
`(μ, μ̂, l)`. -/
def sewingTensor (G : S.Glueing p q g S') (γ : SewingFamily D) (l : S'.points → D.Label)
    (μ : D.Label) (d : ℤ) (u : ∀ i, D.module (pointWeight (m := m) D (G.label l μ) i)) :
    StateSpace D (G.label l μ) m :=
  haveI := Classical.decEq (PointIndex S m)
  insertPair (fun h => G.isGlueingMap.1 (Sum.inl_injective h)) u
    (TensorProduct.map
      (moduleCast D (w' := pointWeight (m := m) D (G.label l μ) (Sum.inl p))
        (G.label_left l μ).symm).toLinearMap
      (moduleCast D (w' := pointWeight (m := m) D (G.label l μ) (Sum.inl q))
        (G.label_right l μ).symm).toLinearMap
      (γ μ d))

/-- The coefficient `h(t) t ^ (Δ + d)` of the degree `d` of sewing with a weight `w`. -/
def sewingCoefficient (h : ℂ → ℂ) (w : D.Label) (t : ℝ) (d : ℕ) : ℂ :=
  h t * ((t ^ (D.conformalWeight w + d) : ℝ) : ℂ)

/-- The term `h(t) t ^ (Δ μ + d) Ψ_μ(u ⊗ γ μ d)` of the sewn series of forms `Ψ`. -/
def sewnTerm (G : S.Glueing p q g S') (γ : SewingFamily D) (h : ℂ → ℂ) (l : S'.points → D.Label)
    (c : PointedCurve S m) (Ψ : ∀ μ, FormFamily D (G.label l μ))
    (u : ∀ μ i, D.module (pointWeight (m := m) D (G.label l μ) i)) (t : ℝ) (i : D.Label × ℕ) : ℂ :=
  sewingCoefficient h i.1 t i.2 * Ψ i.1 m c (sewingTensor G γ l i.1 i.2 (u i.1))

/-- The forms `Φ` of the glued surface are **sewn at `t`** from the forms `Ψ` near the curve `c`:
with the factor `h`, for every curve plumbed from `c` with parameter `t`, on every tensor, the
value of `Φ` is the sum of the series of the `Ψ μ` against the sewing elements. -/
def IsSewnAt (G : S.Glueing p q g S') (γ : SewingFamily D) (h : ℂ → ℂ) (t : ℝ)
    (l : S'.points → D.Label) (c : PointedCurve S m) (Φ : FormFamily D l)
    (Ψ : ∀ μ, FormFamily D (G.label l μ)) : Prop :=
  ∀ c' : PointedCurve S' m, PointedCurve.IsPlumbed G c t c' →
    ∀ (u' : ∀ i, D.module (pointWeight D l i))
      (u : ∀ μ i, D.module (pointWeight D (G.label l μ) i)),
      (∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
        moduleCast D (w' := pointWeight (m := m) D l (Sum.inl y)) (G.label_collapse l μ y x hx)
          (u μ (Sum.inl x)) = u' (Sum.inl y)) →
      (∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) →
        HasSum (sewnTerm G γ h l c Ψ u t) (Φ m c' (PiTensorProduct.tprod ℂ u'))

/-- The forms `Φ i` are **sewn near `c`** from the forms `Ψ i`: one factor serves all the indices,
and for all small parameters `t > 0` each `Φ i` is sewn at `t` from the `Ψ i`. -/
def IsSewnNear (G : S.Glueing p q g S') (γ : SewingFamily D) (c : PointedCurve S m) {ι : Type*}
    (l : ι → S'.points → D.Label) (Φ : ∀ i, FormFamily D (l i))
    (Ψ : ∀ i μ, FormFamily D (G.label (l i) μ)) : Prop :=
  ∃ h, IsSewingFactor h ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, IsSewnAt G γ h t (l i) c (Φ i) (Ψ i)

/-- **The glueing isomorphisms are sewing.**  For sewing elements `γ`, one family for all
surfaces, and for each glueing and each adapted curve on the surface which is glued there is a
germ `h` with `h(0) = 1`, common to all labels and sections, such that for all small parameters
`t > 0` each section of the glued surface is sewn at `t` from the components of its image under
the glueing isomorphism. -/
def IsSewing (V : BordismB.ModularFunctor D.Label) (e : SectionIdentification V) : Prop :=
  ∃ γ : SewingFamily D, (∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) ∧
    ∀ (S S' : MarkedSurface) (p q : S.points)
      (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
      (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
        IsSewnNear G γ c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
          (fun i => (e _ i.2).1) fun i μ => (e _ (V.glueIso G i.1 i.2 μ)).1

end LevelVacua

end
