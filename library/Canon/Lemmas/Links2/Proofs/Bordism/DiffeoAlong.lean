/-
Surfaces that are diffeomorphic along diffeomorphisms of their boundary curves.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GraphClass
import Canon.Bridge.Proofs.Bord2.Geometry.Reflect
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelCell
import Canon.Other.Proofs.TQFT.Extended.DiffeoCell

/-!
# Diffeomorphisms along the boundary and equivalence of bordisms with corners

The relation `Canon.TwoBordism.IsDiffeomorphicAlong φ ψ S S'` compares two surfaces in a product of
lines and Hilbert space by diffeomorphisms that are `φ` on the lower boundary curve and `ψ` on the
upper one. The official relation `BordismB.TwoBordism.Equiv` compares abstract oriented surfaces
with corners by diffeomorphisms that are the identity near the boundary. A surface `S` becomes an
abstract one, `Bridge.Bord2.orientedSquare S`, when the product is cut down to a square.

* For the identities `φ` and `ψ` the two relations agree; without orientations too.
* For all `φ` and `ψ` that keep the ends of the curves, `S` and `S'` are diffeomorphic along `φ` and
  `ψ` exactly when `S` followed by the mapping cylinder of `ψ` is equivalent to the mapping cylinder
  of `φ` followed by `S'`.

## Main statements

* `Published2.Links.DiffeoAlong.isDiffeomorphicAlong_iff_equiv`,
  `Published2.Links.DiffeoAlong.isDiffeomorphicAlong_iff_equiv_square`
* `Published2.Links.DiffeoAlong.isDiffeomorphicAlong_iff_vcomp_eq`
* `Published2.Links.DiffeoAlong.isDiffeomorphicAlong_iff_vcomp_ofDiffeo_eq`
-/

noncomputable section

open Canon Set CategoryTheory Bridge.Bord2

namespace Published2.Links.DiffeoAlong

open TwoBordism (IsDiffeomorphicAlong)

section

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N M' N' : MooreBordism X Y}

/-- For the identities of the boundary curves, being diffeomorphic along them is equivalence. -/
theorem isDiffeomorphicAlong_iff_isEquivalent {φ : M.Diffeo M} {ψ : N.Diffeo N}
    (hφ : EqOn φ.toFun id M.toSubmanifold.carrier) (hψ : EqOn ψ.toFun id N.toSubmanifold.carrier)
    {S S' : Canon.TwoBordism M N} : IsDiffeomorphicAlong φ ψ S S' ↔ S.IsEquivalent S' :=
  ⟨fun h => h.isEquivalent hφ hψ, fun h => h.isDiffeomorphicAlong.congr hφ.symm hψ.symm⟩

/-- Surfaces are diffeomorphic along `φ` and `ψ` exactly when the first one followed by the cell of
`ψ` is the cell of `φ` followed by the second one. -/
theorem isDiffeomorphicAlong_iff_comp (φ : M.Diffeo M') (ψ : N.Diffeo N')
    (hφ : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2)
    (hψ : ∃ R, ∀ p ∈ N.toSubmanifold.carrier, R < |p.1| → (ψ.toFun p).2 = p.2)
    (S : Canon.TwoBordism M N) (S' : Canon.TwoBordism M' N') :
    IsDiffeomorphicAlong φ ψ S S' ↔
      TwoCell.mk S ≫ TwoCell.ofDiffeo ψ hψ = TwoCell.ofDiffeo φ hφ ≫ TwoCell.mk S' := by
  obtain ⟨P, hP, h₁⟩ := TwoCell.exists_rep_ofDiffeo φ hφ
  obtain ⟨Q, hQ, h₂⟩ := TwoCell.exists_rep_ofDiffeo ψ hψ
  rw [← hP, ← hQ]
  obtain ⟨V₁, hV₁⟩ := TwoBordism.exists_isVertComp P S'
  obtain ⟨V₂, hV₂⟩ := TwoBordism.exists_isVertComp S Q
  obtain ⟨U₁, hU₁⟩ := TwoBordism.exists_isVertComp (TwoBordism.id M) S
  obtain ⟨U₂, hU₂⟩ := TwoBordism.exists_isVertComp S (TwoBordism.id N)
  obtain ⟨U₃, hU₃⟩ := TwoBordism.exists_isVertComp (TwoBordism.id M') S'
  have e₁ : TwoCell.mk U₁ = TwoCell.mk S :=
    calc TwoCell.mk U₁ = 𝟙 M ≫ TwoCell.mk S := (TwoCell.vcomp_mk hU₁).symm
      _ = TwoCell.mk S := Category.id_comp _
  have e₂ : TwoCell.mk U₂ = TwoCell.mk S :=
    calc TwoCell.mk U₂ = TwoCell.mk S ≫ 𝟙 N := (TwoCell.vcomp_mk hU₂).symm
      _ = TwoCell.mk S := Category.comp_id _
  have e₃ : TwoCell.mk U₃ = TwoCell.mk S' :=
    calc TwoCell.mk U₃ = 𝟙 M' ≫ TwoCell.mk S' := (TwoCell.vcomp_mk hU₃).symm
      _ = TwoCell.mk S' := Category.id_comp _
  have h₃ := (IsDiffeomorphicAlong.refl S).vcomp h₂ hU₂ hV₂
  change _ ↔ (TwoCell.mk S).vcomp (TwoCell.mk Q) = (TwoCell.mk P).vcomp (TwoCell.mk S')
  rw [TwoCell.vcomp_mk hV₂, TwoCell.vcomp_mk hV₁, TwoCell.mk_eq_mk_iff]
  constructor
  · intro h
    have h₄ := h₁.vcomp h hU₁ hV₁
    have h₅ := (TwoCell.mk_eq_mk_iff.1 (e₂.trans e₁.symm)).isDiffeomorphicAlong
    exact ((h₃.symm.trans h₅).trans h₄).isEquivalent (fun _ _ => rfl) fun _ hq => ψ.right_inv hq
  · intro h
    have h₄ : IsDiffeomorphicAlong φ (.refl M') P (TwoBordism.id M') :=
      (h₁.symm.trans (TwoBordism.isDiffeomorphicAlong_id φ)).congr (fun _ _ => rfl)
        fun _ hq => φ.right_inv hq
    have h₅ := h₄.vcomp (IsDiffeomorphicAlong.refl S') hV₁ hU₃
    have h₆ := (TwoCell.mk_eq_mk_iff.1 e₂.symm).isDiffeomorphicAlong
    have h₇ := (TwoCell.mk_eq_mk_iff.1 e₃).isDiffeomorphicAlong
    exact ((((h₆.trans h₃).trans h.isDiffeomorphicAlong).trans h₅).trans h₇).congr
      (fun _ _ => rfl) fun _ _ => rfl

end

/-- With one sign, being diffeomorphic along the identities of the boundary curves is the
equivalence of the unoriented bordisms with corners. -/
theorem isDiffeomorphicAlong_iff_equiv_square {ε : Type} [InvolutiveNeg ε] [Subsingleton ε]
    {X Y : BordismPoints ε} {M N : MooreBordism X Y} {φ : M.Diffeo M} {ψ : N.Diffeo N}
    (hφ : EqOn φ.toFun id M.toSubmanifold.carrier) (hψ : EqOn ψ.toFun id N.toSubmanifold.carrier)
    {S S' : Canon.TwoBordism M N} :
    IsDiffeomorphicAlong φ ψ S S' ↔ (square S).Equiv (square S') :=
  (isDiffeomorphicAlong_iff_isEquivalent hφ hψ).trans ⟨equiv_square, isEquivalent_of_equiv_square⟩

section Oriented

variable {X Y : BordismPoints ℤˣ} {M N M' N' : MooreBordism X Y}

/-- For the identities of the boundary curves, being diffeomorphic along them is the equivalence of
the oriented bordisms with corners. -/
theorem isDiffeomorphicAlong_iff_equiv {φ : M.Diffeo M} {ψ : N.Diffeo N}
    (hφ : EqOn φ.toFun id M.toSubmanifold.carrier) (hψ : EqOn ψ.toFun id N.toSubmanifold.carrier)
    {S S' : Canon.TwoBordism M N} :
    IsDiffeomorphicAlong φ ψ S S' ↔ (orientedSquare S).Equiv (orientedSquare S') :=
  (isDiffeomorphicAlong_iff_isEquivalent hφ hψ).trans
    ⟨equiv_orientedSquare, isEquivalent_of_equiv_orientedSquare⟩

open BordismB.TwoBordism in
/-- Surfaces are diffeomorphic along `φ` and `ψ` exactly when, as classes of oriented bordisms with
corners, the first one followed by the cell of `ψ` is the cell of `φ` followed by the second one. -/
theorem isDiffeomorphicAlong_iff_vcomp_eq (φ : M.Diffeo M') (ψ : N.Diffeo N')
    (hφ : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2)
    (hψ : ∃ R, ∀ p ∈ N.toSubmanifold.carrier, R < |p.1| → (ψ.toFun p).2 = p.2)
    (S : Canon.TwoBordism M N) (S' : Canon.TwoBordism M' N') :
    IsDiffeomorphicAlong φ ψ S S' ↔
      Class.vcomp (Class.mk (orientedSquare S)) (orientedSquareClass (TwoCell.ofDiffeo ψ hψ)) =
        Class.vcomp (orientedSquareClass (TwoCell.ofDiffeo φ hφ))
          (Class.mk (orientedSquare S')) := by
  rw [isDiffeomorphicAlong_iff_comp φ ψ hφ hψ, ← orientedSquareClass_mk, ← orientedSquareClass_mk,
    ← orientedSquareClass_comp, ← orientedSquareClass_comp, orientedSquareClass_injective.eq_iff]

/-- The diffeomorphism `φ'` of slabs is the diffeomorphism `φ` of curves read in the slabs, which
are the curves with the line of time shrunk by `E`. -/
def IsRead (φ : M.Relabelling M')
    (φ' : BordismB.CollarDiffeo (orientedSlab M) (orientedSlab M')) : Prop :=
  ∃ (r : ℝ) (E : ℝ → ℝ) (hE : IsNormaliser r E), M.length + 1 ≤ r ∧ M'.length + 1 ≤ r ∧
    ∀ k : Slab M, slabVal (M := M') (φ' k) = relabelMap φ hE (slabVal k)

open BordismB.TwoBordism in
/-- Let `φ` and `ψ` be diffeomorphisms of curves that keep time far out and fix the points of the
ends. They are diffeomorphisms of slabs, and surfaces are diffeomorphic along `φ` and `ψ` exactly
when, as classes of oriented bordisms with corners, the first one followed by the mapping cylinder
of `ψ` is the mapping cylinder of `φ` followed by the second one. -/
theorem isDiffeomorphicAlong_iff_vcomp_ofDiffeo_eq (φ : M.Relabelling M') (ψ : N.Relabelling N')
    (hs : EqOn φ.source.toFun id X.toSubmanifold.carrier)
    (ht : EqOn φ.target.toFun id Y.toSubmanifold.carrier)
    (hs' : EqOn ψ.source.toFun id X.toSubmanifold.carrier)
    (ht' : EqOn ψ.target.toFun id Y.toSubmanifold.carrier) :
    ∃ φ' ψ', IsRead φ φ' ∧ IsRead ψ ψ' ∧
      ∀ (S : Canon.TwoBordism M N) (S' : Canon.TwoBordism M' N'),
        IsDiffeomorphicAlong φ.toDiffeo ψ.toDiffeo S S' ↔
          Class.vcomp (Class.mk (orientedSquare S)) (Class.ofDiffeo ψ') =
            Class.vcomp (Class.ofDiffeo φ') (Class.mk (orientedSquare S')) := by
  obtain ⟨r, E, hE, φ', h₁, h₂, hφ, hφ'⟩ := exists_orientedSquareClass_ofRelabelling φ hs ht
  obtain ⟨r', E', hE', ψ', h₁', h₂', hψ, hψ'⟩ := exists_orientedSquareClass_ofRelabelling ψ hs' ht'
  refine ⟨φ', ψ', ⟨r, E, hE, h₁, h₂, hφ⟩, ⟨r', E', hE', h₁', h₂', hψ⟩, fun S S' => ?_⟩
  rw [← hφ', ← hψ']
  exact isDiffeomorphicAlong_iff_vcomp_eq _ _ (TwoCell.exists_fix φ hs ht)
    (TwoCell.exists_fix ψ hs' ht') S S'

end Oriented

end Published2.Links.DiffeoAlong
