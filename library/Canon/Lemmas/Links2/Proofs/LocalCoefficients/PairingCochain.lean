import Canon.Lemmas.Goldman.Product.CoverPairing
import Canon.Lemmas.Links2.LocalCoefficients.Pairing
import Canon.Published2.LocalCoefficients.Cup
import Canon.Published2.LocalCoefficients.OfRepresentation

/-!
# The pairing of two functions on the universal cover as a cup product

Let the fundamental group of a space act on a module with an invariant bilinear form, and take two
functions on the universal cover with values in this module.  The changes of such a function along
the singular edges are a cochain with coefficients in the local system of the representation.  The
pairing cochain of the two functions is the cup product of the cochains of their changes.

## Main results

* `Published2.Links.LocalCoefficients.edgeChange`: the cochain of the changes of a function.
* `Published2.Links.LocalCoefficients.cup_edgeChange`: the pairing cochain is the cup product.
-/

open CategoryTheory Simplicial MulOpposite
open Published2.LocalCoefficients

noncomputable section

namespace Published2.Links.LocalCoefficients

variable {S : Type} [TopologicalSpace S] {x : S} {k : Type} [CommRing k] {V : Type}
  [AddCommGroup V] [Module k V] (ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V)
  (B : LinearMap.BilinForm k V) (q : ∀ y, Path x y)

/-- The local system of a representation of the fundamental group in which the product runs through
the first loop first. -/
abbrev oppositeSystem : LocalSystem.{0, 0, 0} k S :=
  ofRepresentation (fun y => .mk (q y)) (ρ.comp (MulEquiv.inv' (FundamentalGroup S x)).toMonoidHom)

/-- The changes of a function on the universal cover along the lifts of the singular edges, as a
cochain with coefficients in the local system of the representation. -/
def edgeChange (P : UniversalCover S x → V) : Cochain (oppositeSystem ρ q) 1 := fun σ =>
  Goldman.pathDiff q P (Hurewicz.simplexPath (((TopCat.of S).toSSetObjEquiv _).symm σ))

/-- A path acts in the local system as the loop does that runs along the path backwards, closed up
by the chosen paths. -/
theorem oppositeSystem_map {a b : S} (p : Path a b) (v : V) :
    ((oppositeSystem ρ q).map (FundamentalGroupoid.fromPath (.mk p))).hom v =
      ρ (Goldman.closedElem q p.symm) v := by
  refine congrArg (fun g : (FundamentalGroup S x)ᵐᵒᵖ => ρ g v) (congrArg op ?_)
  show Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.trans (.mk (q a))
    (Path.Homotopic.Quotient.trans (.mk p) (Path.Homotopic.Quotient.symm (.mk (q b))))) = _
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- The transport from the vertex `1` to the vertex `0` of a singular triangle is the action of the
loop of the edge between them. -/
theorem transport_oppositeSystem (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌) (v : V) :
    transport (oppositeSystem ρ q) ((TopCat.of S).toSSetObjEquiv _ τ) (stdSimplex.vertex 1)
      (stdSimplex.vertex 0) v =
        ρ (Goldman.edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ)) v := by
  rw [← map_eq_transport _ (Hurewicz.edgePath 2 0 1 rfl rfl).symm]
  refine (oppositeSystem_map ρ q _ v).trans (congrArg (fun g => ρ g v) ?_)
  refine Goldman.closedElem_congr q _ (Hurewicz.simplexPath _) fun t => ?_
  exact congrArg (fun s => (TopCat.of S).toSSetObjEquiv _ τ (Hurewicz.edgePath 2 0 1 rfl rfl s))
    (unitInterval.symm_symm t)

/-- **The pairing cochain is a cup product.**  For every invariant bilinear form and all functions
`P` and `H` on the universal cover, the pairing cochain of `P` and `H` has on each singular triangle
the value of the cup product of the cochains of their changes. -/
theorem cup_edgeChange (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b) (P H : UniversalCover S x → V)
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌) :
    cup (pairing (L := oppositeSystem ρ q) (M := oppositeSystem ρ q)
        (N := constant S (ModuleCat.of k k)) (fun _ => B) fun _ => hB _) (show 1 + 1 = 2 from rfl)
        (edgeChange ρ q P) (edgeChange ρ q H) ((TopCat.of S).toSSetObjEquiv _ τ) =
      Goldman.pairingCochain ρ B q P H τ := by
  set σ := (TopCat.of S).toSSetObjEquiv _ τ
  let t (p : stdSimplex ℝ (Fin 3)) : V →ₗ[k] V :=
    transport (oppositeSystem ρ q) σ p (stdSimplex.vertex 0)
  have e : (fun i : Fin 2 => (⟨i, by omega⟩ : Fin 3)) = Fin.succAbove 2 := by decide
  have e' : (fun i : Fin 2 => (⟨1 + i, by omega⟩ : Fin 3)) = Fin.succAbove 0 := by decide
  have h : t (simplexMap (Fin.succAbove (2 : Fin 3)) (stdSimplex.vertex 0)) = LinearMap.id :=
    (congrArg t (stdSimplex.map_vertex _ _)).trans (transport_self _ _ _)
  have h' : t (simplexMap (Fin.succAbove (0 : Fin 3)) (stdSimplex.vertex 0)) =
      t (stdSimplex.vertex 1) := congrArg t (stdSimplex.map_vertex _ _)
  change B (t (simplexMap _ (stdSimplex.vertex 0)) (edgeChange ρ q P (σ.comp (simplexMap _))))
    (t (simplexMap _ (stdSimplex.vertex 0)) (edgeChange ρ q H (σ.comp (simplexMap _)))) = _
  rw [e, e', h, h']
  exact congrArg (B _) (transport_oppositeSystem ρ q τ _)

end Published2.Links.LocalCoefficients
