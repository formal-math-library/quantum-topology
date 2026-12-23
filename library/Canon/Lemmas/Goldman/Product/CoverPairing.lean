/-
The cup product of two cocycles as the pairing of two functions on the universal cover.
-/
import Canon.Lemmas.Goldman.Loops.Prefix
import Canon.Lemmas.Goldman.Product.CrossingCocycle
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain

/-!
# The pairing cochain of two functions on the universal cover

Let `P`, `H` be functions on the universal cover which the deck translations change by a
representation and the cocycles `u`, `v`.  The change of `P` along the first edge of a singular
triangle, paired with the change of `H` along the last edge, both read on a lift of the triangle,
is a two-cocycle.  On a fundamental cycle it has the value of the cup product of `u` and `v`.

* `Goldman.pathDiff`: the change of a function along the lift of a path.
* `Goldman.pairingCochain`: the cochain.
* `Goldman.pairingCochain_eq_of_lift`: its value on any lift.
* `Goldman.pairingPrimitive`: the cochain whose coboundary is its difference from the cup product.
* `Goldman.exists_cupPairing_eq_pairingCochain`: the cup product on the fundamental cycle.
-/

open Set Filter Topology MulOpposite CategoryTheory Simplicial AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

section Paths

variable {S : Type*} [TopologicalSpace S] {x : S} {k : Type*} [CommRing k] {V : Type*}
  [AddCommGroup V] [Module k V] {ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V}
  {P : UniversalCover S x → V} {u : (FundamentalGroup S x)ᵐᵒᵖ → V} (q : ∀ y, Path x y)

/-- The point of the universal cover of the chosen path to a point. -/
def chosenLift (y : S) : UniversalCover S x :=
  ⟨y, Path.Homotopic.Quotient.mk (q y)⟩

/-- The change of a function on the universal cover along the lift of a path that starts on the
chosen path of its first end. -/
def pathDiff (P : UniversalCover S x → V) {a b : S} (p : Path a b) : V :=
  P ⟨b, (Path.Homotopic.Quotient.mk (q a)).trans (Path.Homotopic.Quotient.mk p)⟩ -
    P ⟨a, Path.Homotopic.Quotient.mk (q a)⟩

/-- The element of a path closed up by the chosen paths. -/
def closedElem {a b : S} (p : Path a b) : (FundamentalGroup S x)ᵐᵒᵖ :=
  classElem (Path.Homotopic.Quotient.mk ((q a).trans (p.trans (q b).symm)))

/-- The change only depends on the underlying map of the path. -/
theorem pathDiff_congr {a b a' b' : S} (p : Path a b) (p' : Path a' b') (h : ∀ t, p t = p' t) :
    pathDiff q P p = pathDiff q P p' := by
  obtain rfl : a = a' := by rw [← p.source, ← p'.source, h]
  obtain rfl : b = b' := by rw [← p.target, ← p'.target, h]
  obtain rfl : p = p' := Path.ext (funext h)
  rfl

/-- The element only depends on the underlying map of the path. -/
theorem closedElem_congr {a b a' b' : S} (p : Path a b) (p' : Path a' b') (h : ∀ t, p t = p' t) :
    closedElem q p = closedElem q p' := by
  obtain rfl : a = a' := by rw [← p.source, ← p'.source, h]
  obtain rfl : b = b' := by rw [← p.target, ← p'.target, h]
  obtain rfl : p = p' := Path.ext (funext h)
  rfl

/-- The values of an equivariant function at a translated lift. -/
theorem apply_mk_trans (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    (e : Path.Homotopic.Quotient x x) {y : S} (d : Path.Homotopic.Quotient x y) :
    P ⟨y, e.trans d⟩ = u (classElem e) + ρ (classElem e) (P ⟨y, d⟩) :=
  hP (classElem e) ⟨y, d⟩

/-- The change along any lift of a path. -/
theorem sub_eq_apply_pathDiff (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    {a b : S} (c : Path.Homotopic.Quotient x a) (p : Path a b) :
    P ⟨b, c.trans (Path.Homotopic.Quotient.mk p)⟩ - P ⟨a, c⟩ =
      ρ (classElem (c.trans (Path.Homotopic.Quotient.mk (q a)).symm)) (pathDiff q P p) := by
  set r := Path.Homotopic.Quotient.mk (q a) with hr
  have h1 : c.trans (Path.Homotopic.Quotient.mk p) =
      (c.trans r.symm).trans (r.trans (Path.Homotopic.Quotient.mk p)) := by
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc r.symm r,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have h2 : c = (c.trans r.symm).trans r := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  conv_lhs =>
    rw [h1, apply_mk_trans hP]
    arg 2
    rw [h2, apply_mk_trans hP]
  rw [add_sub_add_left_eq_sub, ← map_sub, pathDiff, hr]

/-- The change along a path in the values of the cocycle and of the function at chosen lifts. -/
theorem pathDiff_eq (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    {a b : S} (p : Path a b) :
    pathDiff q P p = u (closedElem q p) +
      ρ (closedElem q p) (P ⟨b, Path.Homotopic.Quotient.mk (q b)⟩) -
        P ⟨a, Path.Homotopic.Quotient.mk (q a)⟩ := by
  rw [closedElem, ← apply_mk_trans hP, pathDiff, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

omit [AddCommGroup V] in
/-- A function that is locally constant off the points over `C` has the same value at the two
ends of the lift of a path that avoids `C`. -/
theorem apply_eq_of_avoids {C : Set S}
    (hP : ∀ z : UniversalCover S x, z.1 ∉ C → ∀ᶠ z' in 𝓝 z, P z' = P z) {a b : S}
    (c : Path.Homotopic.Quotient x a) (p : Path a b) (hp : ∀ t, p t ∉ C) :
    P ⟨b, c.trans (Path.Homotopic.Quotient.mk p)⟩ = P ⟨a, c⟩ := by
  have hloc : IsLocallyConstant fun τ : ℝ => P (prefixLift p c τ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro τ
    refine (continuous_prefixLift p c).continuousAt.eventually
      (hP (prefixLift p c τ) ?_)
    exact hp _
  have h := hloc.apply_eq_of_preconnectedSpace 1 0
  rwa [prefixLift_one, prefixLift_zero] at h

/-- So its change along the path vanishes. -/
theorem pathDiff_eq_zero {C : Set S}
    (hP : ∀ z : UniversalCover S x, z.1 ∉ C → ∀ᶠ z' in 𝓝 z, P z' = P z) {a b : S}
    (p : Path a b) (hp : ∀ t, p t ∉ C) : pathDiff q P p = 0 :=
  sub_eq_zero.2 (apply_eq_of_avoids hP _ p hp)

end Paths

section Cochain

variable {S : Type} [TopologicalSpace S] {x : S} {k : Type} [CommRing k] {V : Type*}
  [AddCommGroup V] [Module k V] (ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V)
  (B : LinearMap.BilinForm k V) (q : ∀ y, Path x y)

/-- The pairing cochain of two functions on the universal cover: the change of the first along
the edge `01`, paired with the change of the second along the edge `12` of a lifted triangle. -/
def pairingCochain (P H : UniversalCover S x → V) : singularCochain S k 2 := fun τ =>
  B (pathDiff q P (Hurewicz.simplexPath ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ)))
    (ρ (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ))
      (pathDiff q H (Hurewicz.simplexPath ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ))))

/-- The cochain of edges whose coboundary is the difference of the pairing cochain from the cup
product: the value of `P` at the chosen lift of the start of an edge, paired with the change of `H`
along the edge, less the value of the cocycle `u` paired with the value of `H` at the end. -/
def pairingPrimitive (P H : UniversalCover S x → V) (u : (FundamentalGroup S x)ᵐᵒᵖ → V) :
    singularCochain S k 1 := fun e =>
  B (P (chosenLift q (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 1 e))))
    (pathDiff q H (Hurewicz.simplexPath e)) -
  B (u (edgeLoop q e)) (ρ (edgeLoop q e)
    (H (chosenLift q (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 0 e)))))

variable {ρ B} {P H : UniversalCover S x → V} {u v : (FundamentalGroup S x)ᵐᵒᵖ → V}

/-- The value of the pairing cochain on any lift of the triangle. -/
theorem pairingCochain_eq_of_lift
    (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z))
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌) {a b d : S} (c : Path.Homotopic.Quotient x a)
    (p : Path a b) (p' : Path b d)
    (hp : ∀ t, p t = Hurewicz.simplexPath ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) t)
    (hp' : ∀ t, p' t = Hurewicz.simplexPath ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ) t) :
    pairingCochain ρ B q P H τ =
      B (P ⟨b, c.trans (Path.Homotopic.Quotient.mk p)⟩ - P ⟨a, c⟩)
        (H ⟨d, (c.trans (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk p')⟩ -
          H ⟨b, c.trans (Path.Homotopic.Quotient.mk p)⟩) := by
  have he : classElem ((c.trans (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (q b)).symm) =
      classElem (c.trans (Path.Homotopic.Quotient.mk (q a)).symm) *
        edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) := by
    rw [show edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) = closedElem q p from
      closedElem_congr q _ p fun t => (hp t).symm, closedElem, ← classElem_trans]
    refine congrArg classElem ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc _ (Path.Homotopic.Quotient.mk (q a)),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [sub_eq_apply_pathDiff q hP, sub_eq_apply_pathDiff q hH, he, map_mul, Module.End.mul_apply,
    hB, pairingCochain, pathDiff_congr q _ _ hp, pathDiff_congr q _ _ hp']

/-- A triangle whose first edge avoids `C` has no pairing. -/
theorem pairingCochain_eq_zero_of_fst {C : Set S}
    (hP : ∀ z : UniversalCover S x, z.1 ∉ C → ∀ᶠ z' in 𝓝 z, P z' = P z)
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌)
    (h : ∀ t, Hurewicz.simplexPath ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) t ∉ C) :
    pairingCochain ρ B q P H τ = 0 := by
  rw [pairingCochain, pathDiff_eq_zero q hP _ h, map_zero, LinearMap.zero_apply]

/-- A triangle whose last edge avoids `C` has no pairing. -/
theorem pairingCochain_eq_zero_of_snd {C : Set S}
    (hH : ∀ z : UniversalCover S x, z.1 ∉ C → ∀ᶠ z' in 𝓝 z, H z' = H z)
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌)
    (h : ∀ t, Hurewicz.simplexPath ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ) t ∉ C) :
    pairingCochain ρ B q P H τ = 0 := by
  rw [pairingCochain, pathDiff_eq_zero q hH _ h, map_zero, map_zero]

variable [PathConnectedSpace S]

/-- A two-cocycle of the group, read on the edges of the triangles, is a cocycle. -/
theorem singularCoboundary_comp_edgePair
    {f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → k}
    (hf : ∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) :
    singularCoboundary k S k 2 (fun τ => f (edgePair q τ).1 (edgePair q τ).2) = 0 := by
  funext σ
  have e01 := (TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 1) (i := 0) (j := 0)
    le_rfl σ
  have e02 := (TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 1) (i := 0) (j := 1)
    (by decide) σ
  have e03 := (TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 1) (i := 0) (j := 2)
    (by decide) σ
  have e13 := (TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 1) (i := 1) (j := 2)
    (by decide) σ
  have e23 := (TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 1) (i := 2) (j := 2)
    le_rfl σ
  show ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) •
    f (edgePair q ((TopCat.toSSet.obj (TopCat.of S)).δ i σ)).1
      (edgePair q ((TopCat.toSSet.obj (TopCat.of S)).δ i σ)).2 = 0
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at e01 e02 e03 e13 e23
  have hbc := edgeLoop_triangle q ((TopCat.toSSet.obj (TopCat.of S)).δ 0 σ)
  have hab := edgeLoop_triangle q ((TopCat.toSSet.obj (TopCat.of S)).δ 3 σ)
  simp only [edgePair, Fin.sum_univ_four, e01, e02, e03, ← e13, e23, hbc, hab, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_succ,
    one_smul, neg_smul, mul_neg, mul_one, neg_neg]
  linear_combination hf (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2
    ((TopCat.toSSet.obj (TopCat.of S)).δ 2 σ))) (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2
    ((TopCat.toSSet.obj (TopCat.of S)).δ 0 σ))) (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 0
    ((TopCat.toSSet.obj (TopCat.of S)).δ 0 σ)))

omit [PathConnectedSpace S] in
/-- The cup product of two cocycles is a cocycle of the group. -/
theorem pairing_cup_cocycle (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hu : ∀ a b, u (a * b) = u a + ρ a (u b)) (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    (a b d : (FundamentalGroup S x)ᵐᵒᵖ) :
    B (u b) (ρ b (v d)) + B (u a) (ρ a (v (b * d))) =
      B (u (a * b)) (ρ (a * b) (v d)) + B (u a) (ρ a (v b)) := by
  simp only [hu, hv, map_add, map_mul, Module.End.mul_apply, LinearMap.add_apply, hB]
  abel

/-- **The pairing cochain is the cup product, up to a coboundary.** -/
theorem pairingCochain_eq_add (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hu : ∀ a b, u (a * b) = u a + ρ a (u b)) (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z)) :
    pairingCochain ρ B q P H =
      (fun τ => B (u (edgePair q τ).1) (ρ (edgePair q τ).1 (v (edgePair q τ).2))) +
        singularCoboundary k S k 1 (pairingPrimitive ρ B q P H u) := by
  let st : (TopCat.toSSet.obj (TopCat.of S)) _⦋1⦌ → S := fun e =>
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 1 e)
  let en : (TopCat.toSSet.obj (TopCat.of S)) _⦋1⦌ → S := fun e =>
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 0 e)
  have hψ : pairingPrimitive ρ B q P H u = fun e =>
      B (P (chosenLift q (st e))) (pathDiff q H (Hurewicz.simplexPath e)) -
        B (u (edgeLoop q e)) (ρ (edgeLoop q e) (H (chosenLift q (en e)))) := rfl
  rw [hψ]
  funext τ
  have hPd : ∀ e, pathDiff q P (Hurewicz.simplexPath e) =
      u (edgeLoop q e) + ρ (edgeLoop q e) (P (chosenLift q (en e))) - P (chosenLift q (st e)) :=
    fun e => pathDiff_eq q hP (Hurewicz.simplexPath e)
  have hHd : ∀ e, pathDiff q H (Hurewicz.simplexPath e) =
      v (edgeLoop q e) + ρ (edgeLoop q e) (H (chosenLift q (en e))) - H (chosenLift q (st e)) :=
    fun e => pathDiff_eq q hH (Hurewicz.simplexPath e)
  have f0 : en ((TopCat.toSSet.obj (TopCat.of S)).δ 1 τ) =
      en ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ) :=
    congrArg TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 0)
      (i := 0) (j := 0) le_rfl τ)
  have f1 : st ((TopCat.toSSet.obj (TopCat.of S)).δ 1 τ) =
      st ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) :=
    congrArg TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 0)
      (i := 1) (j := 1) le_rfl τ).symm
  have f2 : en ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) =
      st ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ) :=
    congrArg TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 0)
      (i := 0) (j := 1) (by decide) τ)
  rw [Pi.add_apply, singularCoboundary]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, pairingCochain, edgePair, Nat.reduceAdd,
    Fin.sum_univ_three, hPd, hHd, edgeLoop_triangle, f0, f1, f2, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_succ, one_smul, neg_smul, mul_neg, mul_one, neg_neg]
  simp only [hu, hv, map_add, map_sub, map_mul, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, hB]
  abel

/-- The pairing cochain of equivariant functions is a cocycle. -/
theorem singularCoboundary_pairingCochain (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hu : ∀ a b, u (a * b) = u a + ρ a (u b)) (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z)) :
    singularCoboundary k S k 2 (pairingCochain ρ B q P H) = 0 := by
  rw [pairingCochain_eq_add q hB hu hv hP hH, map_add, singularCoboundary_singularCoboundary,
    singularCoboundary_comp_edgePair q (f := fun a b => B (u a) (ρ a (v b)))
      (pairing_cup_cocycle hB hu hv), add_zero]

/-- **The pairing cochain on a chain**: the cup product and a value on the boundary. -/
theorem linearCombination_pairingCochain (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hu : ∀ a b, u (a * b) = u a + ρ a (u b)) (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z)) (z : singularChain S 2) :
    Finsupp.linearCombination ℤ (pairingCochain ρ B q P H) z =
      Finsupp.linearCombination ℤ
          (fun τ => B (u (edgePair q τ).1) (ρ (edgePair q τ).1 (v (edgePair q τ).2))) z +
        Finsupp.linearCombination ℤ (pairingPrimitive ρ B q P H u)
          (singularChainBoundary S 2 z) := by
  rw [pairingCochain_eq_add q hB hu hv hP hH, ← linearCombination_singularCoboundary_eq (R := k)]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]

omit [PathConnectedSpace S] in
/-- The value on a loop along which the first function does not change. -/
theorem pairingPrimitive_eq_of_pathDiff_eq_zero (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z))
    (e : (TopCat.toSSet.obj (TopCat.of S)) _⦋1⦌)
    (he : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 0 e) =
      TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 1 e))
    (h : pathDiff q P (Hurewicz.simplexPath e) = 0) :
    pairingPrimitive ρ B q P H u e =
      B (P (chosenLift q (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 1 e))))
        (v (edgeLoop q e)) := by
  set y := chosenLift q (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of S)).δ 1 e))
  have hu : u (edgeLoop q e) = P y - ρ (edgeLoop q e) (P y) := by
    have h1 : u (edgeLoop q e) + ρ (edgeLoop q e) (P (chosenLift q _)) - P y = 0 :=
      (pathDiff_eq q hP (Hurewicz.simplexPath e)).symm.trans h
    rw [he] at h1
    exact eq_sub_of_add_eq (sub_eq_zero.1 h1)
  have hv : pathDiff q H (Hurewicz.simplexPath e) =
      v (edgeLoop q e) + ρ (edgeLoop q e) (H (chosenLift q _)) - H y :=
    pathDiff_eq q hH (Hurewicz.simplexPath e)
  rw [pairingPrimitive, hv, he, hu]
  simp only [map_add, map_sub, LinearMap.sub_apply, hB]
  ring

end Cochain

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) {x : S}
  {k : Type} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V} {B : LinearMap.BilinForm k V}
  {P H : UniversalCover S x → V} {u v : (FundamentalGroup S x)ᵐᵒᵖ → V}
  {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}

/-- **The cup product on the fundamental cycle.**  It is the value on a fundamental cycle of the
pairing cochain of the two functions, which is a cocycle. -/
theorem exists_cupPairing_eq_pairingCochain (hc : IsFundamentalGroupCycle oS x c)
    (hB : ∀ δ a b, B (ρ δ a) (ρ δ b) = B a b)
    (hu : ∀ a b, u (a * b) = u a + ρ a (u b)) (hv : ∀ a b, v (a * b) = v a + ρ a (v b))
    (hP : ∀ δ z, P (deckMap (loopClassOf δ) z) = u δ + ρ δ (P z))
    (hH : ∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z)) :
    ∃ (z : singularChain S 2) (q : ∀ y, Path x y), Manifold.IsFundamentalCycle oS z ∧
      singularCoboundary k S k 2 (pairingCochain ρ B q P H) = 0 ∧
      Finsupp.linearCombination ℤ (fun ab => B (u ab.1) (ρ ab.1 (v ab.2))) c =
        Finsupp.linearCombination ℤ (pairingCochain ρ B q P H) z := by
  obtain ⟨z, q, hz, hval⟩ := hc.exists_linearCombination_eq oS
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨z, q, hz, singularCoboundary_pairingCochain q hB hu hv hP hH, ?_⟩
  rw [hval (fun a b => B (u a) (ρ a (v b))) (pairing_cup_cocycle hB hu hv),
    linearCombination_pairingCochain q hB hu hv hP hH, hz.boundary_eq_zero, map_zero, add_zero]

end Surface

end Goldman

end
