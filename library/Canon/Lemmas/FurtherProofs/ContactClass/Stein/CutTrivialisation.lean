/-
Cut trivialisations of open books.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PositiveTwist

/-!
# Cut trivialisations of open books

The complement of the binding of an open book is trivial after it is cut along finitely many curves
in pages if its pages are carried to one of them along a turning field that is smooth off the
curves.  Near a cut the orbits of the field turn about the curve.

## Main definition

* `FurtherProofs.ContactClass.IsCutTrivialisation`: the transport to the page of angle `π`, the
  turning field and the coordinates about the cuts.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherProofs.ContactClass

/-- The rectangle `|Re ζ| < δ`, `|Im ζ| < 1` of the plane. -/
def cutBox (δ : ℝ) : Set ℂ := {ζ | |ζ.re| < δ ∧ |ζ.im| < 1}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {κ : Type*}

/-- The curves along which an open book is cut: the cores of the solid tori `U p`. -/
def cuts (U : κ → ℝ × ℂ → M) : Set M := {x | ∃ p a, U p (a, 0) = x}

/-- The map `τ` *carries the pages* of the open book with binding `L` and angle `π` *to the page of
angle `π`*, along the turning field `v`, off the cores of the solid tori `U p`.  The solid torus
`U p` has coordinates `a`, an angle, and `ζ` in a rectangle; it lies about the angle `θ p`, and the
angle of the pages grows with the real part of `ζ`.  The point `(a, ζ)` is carried to the point
with the coordinate `γ p (a + arg ζ, ζ)` of the annulus `A p` in the page. -/
structure IsCutTrivialisation (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n)
    (π : M → ℂ) (T : Knot.Tube L) (c δ : ℝ) (θ : κ → ℝ) (U : κ → ℝ × ℂ → M) (A : κ → ℂ → M)
    (γ : κ → ℝ × ℂ → ℂ) (τ : M → M) (v : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  /-- The angle grows with the real part of `ζ`. -/
  speed_pos : 0 < c
  /-- The rectangle is not empty. -/
  width_pos : 0 < δ
  /-- The solid tori miss the page of angle `π`. -/
  abs_add_lt : ∀ p, |θ p| + c * δ < Real.pi
  /-- The solid tori lie over disjoint intervals of angles. -/
  le_abs_sub : Pairwise fun p q => 2 * (c * δ) ≤ |θ p - θ q|
  /-- The coordinates of the solid tori are smooth. -/
  contMDiffOn_torus : ∀ p,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (U p) (univ ×ˢ cutBox δ)
  /-- The coordinates of the solid tori are immersions. -/
  injective_mfderiv_torus : ∀ p, ∀ q ∈ (univ ×ˢ cutBox δ : Set (ℝ × ℂ)),
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U p) q)
  /-- The coordinates of the solid tori are injective up to the period of the first one. -/
  torus_eq_iff : ∀ p a a', ∀ ζ ∈ cutBox δ, ∀ ζ' ∈ cutBox δ,
    U p (a, ζ) = U p (a', ζ') ↔ ζ = ζ' ∧ ∃ k : ℤ, a' = a + k * (2 * Real.pi)
  /-- The angle of the pages in the solid tori. -/
  angle_torus : ∀ p a, ∀ ζ ∈ cutBox δ, π (U p (a, ζ)) = Circle.exp (θ p + c * ζ.re)
  /-- The solid tori miss the tubes about the binding. -/
  torus_notMem : ∀ p a, ∀ ζ ∈ cutBox δ, U p (a, ζ) ∉ T.closedTube
  /-- The maps `A p` are positive annuli in the page of angle `π`. -/
  isTwistAnnulus : ∀ p, IsTwistAnnulus o L π (A p)
  /-- The coordinates of the transport are smooth, also at the core. -/
  contDiffOn_coord : ∀ p, ContDiffOn ℝ ∞ (γ p) (univ ×ˢ cutBox δ)
  /-- The coordinates of the transport have the period of the angle. -/
  coord_add : ∀ p b ζ, γ p (b + 2 * Real.pi, ζ) = γ p (b, ζ)
  /-- On the page of the core the coordinates of the transport are polar coordinates. -/
  coord_I : ∀ p b, ∀ w : ℝ, |w| < 1 →
    γ p (b, w * Complex.I) = (3 / 2 - w) * Complex.exp (b * Complex.I)
  /-- The coordinates of the transport lie in the annulus, except perhaps near the edge. -/
  norm_coord : ∀ p b, ∀ ζ ∈ cutBox δ, |ζ.im| ≤ 7 / 8 → 1 / 2 < ‖γ p (b, ζ)‖ ∧ ‖γ p (b, ζ)‖ < 3
  /-- The transport of the solid tori. -/
  transport_torus : ∀ p a, ∀ ζ ∈ cutBox δ, ζ ≠ 0 →
    τ (U p (a, ζ)) = A p (γ p (a + ζ.arg, ζ))
  /-- Only points of the middle part of the solid torus are carried from the pages near the core to
  the middle part of the annulus. -/
  exists_torus_eq : ∀ p, ∀ x ∉ L.carrier ∪ cuts U, ∀ s : ℝ, |s| < δ →
    π x = Circle.exp (θ p + c * s) → ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → τ x = A p z →
      ∃ a, ∃ ζ ∈ cutBox δ, |ζ.im| ≤ 3 / 4 ∧ U p (a, ζ) = x
  /-- The points of the page of angle `π` stay where they are. -/
  transport_self : ∀ x ∉ L.carrier, π x = -1 → τ x = x
  /-- The transport is smooth off the binding and the cuts. -/
  contMDiffAt_transport : ∀ x ∉ L.carrier ∪ cuts U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ τ x
  /-- The field is smooth off the cuts. -/
  contMDiffOn_field :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) (cuts U)ᶜ
  /-- The field is the rotation in the tubes about the binding. -/
  field_tube : ∀ i (q : ℝ × ℂ), ‖q.2‖ ≤ 1 → v (T i q) = FarFloer.Contact.turningVelocity T i q
  /-- The angle of the pages grows at unit speed along the field. -/
  mfderiv_angle : ∀ x ∉ L.carrier ∪ cuts U,
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (v x)) = Complex.I * π x
  /-- The transport is constant along the field. -/
  mfderiv_transport : ∀ x ∉ L.carrier ∪ cuts U, mfderiv (𝓡 3) (𝓡 3) τ x (v x) = 0

end FurtherProofs.ContactClass
