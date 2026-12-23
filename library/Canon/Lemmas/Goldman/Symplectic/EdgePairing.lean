/-
The cup product of two cocycles of a path transport on singular triangles.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Goldman.Product.CoverPairing

/-!
# Cocycles of a path transport and their cup product on triangles

A function on the paths of a space is a cocycle twisted by a path transport and a representation
when it depends on a path up to homotopy and the value of a concatenation is the value of the
first path plus the transported value of the second.  The first value along the edge `01` of a
singular triangle paired with the transported second value along the edge `12` is a singular
cocycle; on a fundamental cycle of a closed connected surface its value is that of the cup product
of the two cocycles of loops on a fundamental cycle of the group.  No base point enters the value
on the singular cycle, so it makes sense on surfaces which are not connected.

## Main results

* `Goldman.singularCoboundary_edgePairing`: the pairing is a cocycle.
* `Goldman.linearCombination_edgePairing_congr`: on a cycle it sees only the loops at one point of
  each component.
* `Goldman.IsFundamentalGroupCycle.linearCombination_edgePairing`: the value on a fundamental
  cycle of a closed connected surface.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite SingularSimplex
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- A function of paths takes equal values on paths with the same underlying map. -/
theorem apply_path_congr {X : Type*} [TopologicalSpace X] {α : Sort*}
    (F : ∀ ⦃a b : X⦄, Path a b → α) {a b a' b' : X} (p : Path a b) (p' : Path a' b')
    (h : ∀ t, p t = p' t) : F p = F p' := by
  obtain rfl : a = a' := by rw [← p.source, ← p'.source, h]
  obtain rfl : b = b' := by rw [← p.target, ← p'.target, h]
  obtain rfl : p = p' := Path.ext (funext h)
  rfl

/-- Every element of the fundamental group is the class of a loop. -/
theorem exists_classElem_mk_eq {S : Type*} [TopologicalSpace S] {x : S}
    (δ : (FundamentalGroup S x)ᵐᵒᵖ) :
    ∃ p : Path x x, classElem (Path.Homotopic.Quotient.mk p) = δ := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (loopClassOf δ)
  exact ⟨p, by rw [hp, classElem_loopClassOf]⟩

variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] {k : Type} [CommRing k]
  {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V) (τ : PathTransport X G)

/-- The function `z` on paths is a cocycle twisted by the transport `τ` through `ρ`. -/
structure IsTwistedCocycle (z : ∀ ⦃x y : X⦄, Path x y → V) : Prop where
  /-- Homotopic paths have the same value. -/
  homotopic : ∀ ⦃x y : X⦄ ⦃p p' : Path x y⦄, p.Homotopic p' → z p = z p'
  /-- The value on a concatenation. -/
  trans : ∀ ⦃x y w : X⦄ (p : Path x y) (p' : Path y w),
    z (p.trans p') = z p + ρ (τ.toFun p) (z p')

/-- The value of the first cocycle along the edge `01` of a singular triangle, paired with the
transported value of the second along the edge `12`. -/
def edgePairing (B : LinearMap.BilinForm k V) (za zb : ∀ ⦃x y : X⦄, Path x y → V) :
    singularCochain X k 2 := fun s =>
  B (za (vertexPath s 0 1)) (ρ (τ.edgeValue s 0 1) (zb (vertexPath s 1 2)))

/-- The transport of the loops at a point, as a homomorphism. -/
def transportHom (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* G where
  toFun δ := Quotient.lift (fun p : Path x x => τ.toFun p) (fun _ _ h => τ.map_homotopic h)
    (loopClassOf δ)
  map_one' := τ.map_refl x
  map_mul' δ δ' := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (loopClassOf δ)
    obtain ⟨p', hp'⟩ := Path.Homotopic.Quotient.mk_surjective (loopClassOf δ')
    rw [loopClassOf_mul, ← hp, ← hp', ← Path.Homotopic.Quotient.mk_trans]
    exact τ.map_trans p p'

variable {ρ τ} {B : LinearMap.BilinForm k V} {z za zb zb' : ∀ ⦃x y : X⦄, Path x y → V}

/-- The values of a cocycle on the elements of the fundamental group. -/
def IsTwistedCocycle.loopValue (hz : IsTwistedCocycle ρ τ z) (x : X)
    (δ : (FundamentalGroup X x)ᵐᵒᵖ) : V :=
  Quotient.lift (fun p : Path x x => z p) (fun _ _ h => hz.homotopic h) (loopClassOf δ)

/-- The values on loops are a cocycle of the fundamental group. -/
theorem IsTwistedCocycle.loopValue_mul (hz : IsTwistedCocycle ρ τ z) (x : X)
    (δ δ' : (FundamentalGroup X x)ᵐᵒᵖ) :
    hz.loopValue x (δ * δ') = hz.loopValue x δ + ρ (transportHom τ x δ) (hz.loopValue x δ') := by
  obtain ⟨p, rfl⟩ := exists_classElem_mk_eq δ
  obtain ⟨p', rfl⟩ := exists_classElem_mk_eq δ'
  rw [← classElem_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact hz.trans p p'

/-- The value of the constant path. -/
theorem IsTwistedCocycle.apply_refl (hz : IsTwistedCocycle ρ τ z) (x : X) :
    z (Path.refl x) = 0 := by
  have h := hz.trans (Path.refl x) (Path.refl x)
  rw [hz.homotopic ⟨Path.Homotopy.reflTrans (Path.refl x)⟩, τ.map_refl, map_one] at h
  exact left_eq_add.1 h

/-- The value of a reversed path. -/
theorem IsTwistedCocycle.apply_symm (hz : IsTwistedCocycle ρ τ z) {x y : X} (p : Path x y) :
    z p.symm = -ρ (τ.toFun p)⁻¹ (z p) := by
  have h := hz.trans p p.symm
  rw [← hz.homotopic ⟨Path.Homotopy.reflTransSymm p⟩, hz.apply_refl] at h
  rw [eq_comm, add_eq_zero_iff_eq_neg] at h
  rw [h, map_neg, neg_neg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

/-- The difference of two cocycles is a cocycle. -/
theorem IsTwistedCocycle.sub (hza : IsTwistedCocycle ρ τ za) (hzb : IsTwistedCocycle ρ τ zb) :
    IsTwistedCocycle ρ τ fun _ _ p => za p - zb p where
  homotopic _ _ _ _ h := by rw [hza.homotopic h, hzb.homotopic h]
  trans _ _ _ p p' := by
    rw [hza.trans, hzb.trans, map_sub]
    abel

/-- The pullback of a cocycle along a continuous map. -/
theorem IsTwistedCocycle.comap {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (hz : IsTwistedCocycle ρ τ z) :
    IsTwistedCocycle ρ (τ.comap f) fun _ _ p => z (p.map f.continuous) where
  homotopic _ _ _ _ h := hz.homotopic (h.map f)
  trans _ _ _ p p' := by
    rw [Path.map_trans, hz.trans]
    rfl

/-- A cocycle along the edges of a singular simplex. -/
theorem IsTwistedCocycle.apply_vertexPath (hz : IsTwistedCocycle ρ τ z) {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j l : Fin (n + 1)) :
    z (vertexPath s i l) =
      z (vertexPath s i j) + ρ (τ.edgeValue s i j) (z (vertexPath s j l)) := by
  rw [PathTransport.edgeValue, ← hz.trans]
  refine hz.homotopic ?_
  rw [vertexPath, vertexPath, vertexPath, ← Path.map_trans]
  exact ((stdVertexPath_trans_homotopic i j l).map (toMap s)).symm

/-- A function of paths on the edges of a face. -/
theorem apply_vertexPath_δ {α : Sort*} (F : ∀ ⦃a b : X⦄, Path a b → α) {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (l : Fin (n + 2)) (i j : Fin (n + 1)) :
    F (vertexPath ((TopCat.toSSet.obj (TopCat.of X)).δ l s) i j) =
      F (vertexPath s (l.succAbove i) (l.succAbove j)) :=
  apply_path_congr F _ _ fun t => by rw [vertexPath_δ]; rfl

/-- **The pairing of two cocycles is a singular cocycle.** -/
theorem singularCoboundary_edgePairing (hB : ∀ g a b, B (ρ g a) (ρ g b) = B a b)
    (hza : IsTwistedCocycle ρ τ za) (hzb : IsTwistedCocycle ρ τ zb) :
    singularCoboundary k X k 2 (edgePairing ρ τ B za zb) = 0 := by
  funext s
  rw [singularCoboundary_apply_eq_sum]
  refine (Fin.sum_univ_four _).trans ?_
  simp only [edgePairing, apply_vertexPath_δ za, apply_vertexPath_δ zb, PathTransport.edgeValue_δ]
  have h00 : ((0 : Fin 4).succAbove (0 : Fin 3)) = 1 := rfl
  have h01 : ((0 : Fin 4).succAbove (1 : Fin 3)) = 2 := rfl
  have h02 : ((0 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h10 : ((1 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h11 : ((1 : Fin 4).succAbove (1 : Fin 3)) = 2 := rfl
  have h12 : ((1 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h20 : ((2 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h21 : ((2 : Fin 4).succAbove (1 : Fin 3)) = 1 := rfl
  have h22 : ((2 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h30 : ((3 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h31 : ((3 : Fin 4).succAbove (1 : Fin 3)) = 1 := rfl
  have h32 : ((3 : Fin 4).succAbove (2 : Fin 3)) = 2 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  rw [hza.apply_vertexPath s 0 1 2, hzb.apply_vertexPath s 1 2 3, ← τ.edgeValue_mul s 0 1 2,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  simp only [map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, hB, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, Pi.zero_apply, neg_one_sq,
    show (-1 : ℤ) ^ 3 = -1 by norm_num]
  abel

/-- The pairing of the pulled back cocycles on a chain is the pairing on the image chain. -/
theorem linearCombination_edgePairing_push {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (c : singularChain Y 2) :
    Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb) (singularChainPush 2 f c) =
      Finsupp.linearCombination ℤ (edgePairing ρ (τ.comap f) B
        (fun _ _ p => za (p.map f.continuous)) (fun _ _ p => zb (p.map f.continuous))) c := by
  rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun s => ?_)) c
  have hm : ∀ i j t, vertexPath (singularSimplexMap 2 f s) i j t =
      (vertexPath s i j).map f.continuous t := fun i j t =>
    DFunLike.congr_fun (toMap_singularSimplexMap 2 f s) _
  simp only [Function.comp_apply, edgePairing, PathTransport.edgeValue]
  rw [apply_path_congr za _ _ (hm 0 1), apply_path_congr zb _ _ (hm 1 2),
    apply_path_congr (fun a b p => τ.toFun p) _ _ (hm 0 1)]
  rfl

/-- A cocycle which vanishes on the loops at one point of each component is a coboundary. -/
theorem IsTwistedCocycle.exists_eq_coboundary (hz : IsTwistedCocycle ρ τ z)
    (h : ∀ y, ∃ x, Joined x y ∧ ∀ p : Path x x, z p = 0) :
    ∃ w : X → V, ∀ ⦃a b : X⦄ (p : Path a b), z p = ρ (τ.toFun p) (w b) - w a := by
  choose f hf hf0 using fun c : ZerothHomotopy X => h (Quotient.out c)
  let x₀ : X → X := fun y => f (Quotient.mk _ y)
  have hx₀ : ∀ y, Joined (x₀ y) y := fun y =>
    (hf _).trans (Quotient.mk_out (s := pathSetoid X) y)
  let q : ∀ y, Path (x₀ y) y := fun y => (hx₀ y).somePath
  refine ⟨fun y => ρ (τ.toFun (q y))⁻¹ (z (q y)), fun a b p => ?_⟩
  have hab : x₀ a = x₀ b := congrArg f (Quotient.sound (s := pathSetoid X) ⟨p⟩)
  let q' : Path (x₀ a) b := (q b).cast hab rfl
  have hzq : z q' = z (q b) := apply_path_congr z _ _ fun _ => rfl
  have hτq : τ.toFun q' = τ.toFun (q b) := τ.map_cast (q b) hab rfl
  have hL : z (((q a).trans p).trans q'.symm) = 0 := hf0 (Quotient.mk _ a) _
  rw [hz.trans, hz.trans, hz.apply_symm, τ.map_trans, map_neg, hzq, hτq,
    add_neg_eq_zero] at hL
  have h' := congrArg (ρ (τ.toFun (q a))⁻¹) hL
  simp only [map_add, map_mul, Module.End.mul_apply] at h'
  simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul, map_one,
    Module.End.one_apply] at h'
  rw [add_comm, ← eq_sub_iff_add_eq] at h'
  exact h'.trans (by simp only [map_mul, Module.End.mul_apply])

/-- **On a cycle the pairing sees only the loops at one point of each component.** -/
theorem linearCombination_edgePairing_congr (hB : ∀ g a b, B (ρ g a) (ρ g b) = B a b)
    (hza : IsTwistedCocycle ρ τ za) (hzb : IsTwistedCocycle ρ τ zb)
    (hzb' : IsTwistedCocycle ρ τ zb') (h : ∀ y, ∃ x, Joined x y ∧ ∀ p : Path x x, zb p = zb' p)
    {c : singularChain X 2} (hc : singularChainBoundary X 2 c = 0) :
    Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb) c =
      Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb') c := by
  obtain ⟨w, hw⟩ := (hzb.sub hzb').exists_eq_coboundary fun y => by
    obtain ⟨x, hx, hp⟩ := h y
    exact ⟨x, hx, fun p => sub_eq_zero.2 (hp p)⟩
  let ψ : singularCochain X k 1 := fun e =>
    B (za (vertexPath e 0 1)) (ρ (τ.edgeValue e 0 1) (w (toMap e (stdSimplex.vertex 1))))
  have hkey : edgePairing ρ τ B za zb =
      edgePairing ρ τ B za zb' - singularCoboundary k X k 1 ψ := by
    funext s
    rw [Pi.sub_apply, singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
    simp only [ψ, edgePairing, apply_vertexPath_δ za, PathTransport.edgeValue_δ, toMap_δ_vertex]
    have h00 : ((0 : Fin 3).succAbove (0 : Fin 2)) = 1 := rfl
    have h01 : ((0 : Fin 3).succAbove (1 : Fin 2)) = 2 := rfl
    have h10 : ((1 : Fin 3).succAbove (0 : Fin 2)) = 0 := rfl
    have h11 : ((1 : Fin 3).succAbove (1 : Fin 2)) = 2 := rfl
    have h20 : ((2 : Fin 3).succAbove (0 : Fin 2)) = 0 := rfl
    have h21 : ((2 : Fin 3).succAbove (1 : Fin 2)) = 1 := rfl
    rw [h00, h01, h10, h11, h20, h21]
    rw [sub_eq_iff_eq_add'.1 (hw (vertexPath s 1 2)), hza.apply_vertexPath s 0 1 2,
      ← τ.edgeValue_mul s 0 1 2, PathTransport.edgeValue, PathTransport.edgeValue,
      show ((2 : Fin 3) : ℕ) = 2 from rfl]
    simp only [map_mul, Module.End.mul_apply, map_add, map_sub, LinearMap.add_apply, hB,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, neg_one_sq]
    abel
  rw [hkey, show Finsupp.linearCombination ℤ
      (edgePairing ρ τ B za zb' - singularCoboundary k X k 1 ψ) c =
      Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb') c -
        Finsupp.linearCombination ℤ (singularCoboundary k X k 1 ψ) c by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_sub_distrib, smul_sub],
    linearCombination_singularCoboundary_eq, hc, map_zero, sub_zero]

section Surface

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [PathConnectedSpace X] [CompactSpace X] [T2Space X] {oS : Manifold.Orientation (𝓡 2) X} {x : X}
  {c : (FundamentalGroup X x)ᵐᵒᵖ × (FundamentalGroup X x)ᵐᵒᵖ →₀ ℤ}

/-- **The pairing on a fundamental cycle of a closed connected surface** is the cup product of
the cocycles of loops on the fundamental cycle of the group. -/
theorem IsFundamentalGroupCycle.linearCombination_edgePairing
    (hc : IsFundamentalGroupCycle oS x c) (hB : ∀ g a b, B (ρ g a) (ρ g b) = B a b)
    (hza : IsTwistedCocycle ρ τ za) (hzb : IsTwistedCocycle ρ τ zb) {z₀ : singularChain X 2}
    (hz₀ : Manifold.IsFundamentalCycle oS z₀) :
    Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb) z₀ =
      Finsupp.linearCombination ℤ (fun ab => B (hza.loopValue x ab.1)
        (ρ (transportHom τ x ab.1) (hzb.loopValue x ab.2))) c := by
  let ρ' : Representation k (FundamentalGroup X x)ᵐᵒᵖ V := ρ.comp (transportHom τ x)
  let lift : ∀ {F : ∀ ⦃x y : X⦄, Path x y → V}, IsTwistedCocycle ρ τ F → UniversalCover X x → V :=
    fun {F} hF e => Quotient.lift (fun p : Path x e.1 => F p) (fun _ _ h => hF.homotopic h) e.2
  have hlift : ∀ {F : ∀ ⦃x y : X⦄, Path x y → V} (hF : IsTwistedCocycle ρ τ F) δ e,
      lift hF (deckMap (loopClassOf δ) e) = hF.loopValue x δ + ρ' δ (lift hF e) := by
    intro F hF δ e
    obtain ⟨y, d⟩ := e
    obtain ⟨p, rfl⟩ := exists_classElem_mk_eq δ
    obtain ⟨p', rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
    exact hF.trans p p'
  obtain ⟨z, q, hz, hδ, heq⟩ := exists_cupPairing_eq_pairingCochain oS hc (ρ := ρ') (B := B)
    (P := lift hza) (H := lift hzb) (fun _ a b => hB _ a b) (hza.loopValue_mul x)
    (hzb.loopValue_mul x) (hlift hza) (hlift hzb)
  have hF : pairingCochain ρ' B q (lift hza) (lift hzb) = edgePairing ρ τ B za zb := by
    funext s
    have hp : ∀ (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) t,
        Hurewicz.simplexPath e t = vertexPath e 0 1 t := fun e t => by
      refine congrArg (toMap e) ?_
      show _ = stdSimplex.map ![(0 : Fin 2), 1] _
      rw [show ![(0 : Fin 2), 1] = id from funext fun i => by fin_cases i <;> rfl,
        stdSimplex.map_id_apply]
    rw [pairingCochain_eq_of_lift (x := x) (u := hza.loopValue x) (v := hzb.loopValue x) q
      (fun _ a b => hB _ a b) (hlift hza) (hlift hzb) s
      (Path.Homotopic.Quotient.mk (q (toMap s (stdSimplex.vertex 0)))) (vertexPath s 0 1)
      (vertexPath s 1 2)
      (fun t => by
        rw [hp, apply_vertexPath_δ (fun a b p => (p : unitInterval → X)) s 2 0 1]
        rfl)
      (fun t => by
        rw [hp, apply_vertexPath_δ (fun a b p => (p : unitInterval → X)) s 0 0 1]
        rfl)]
    simp only [lift, ← Path.Homotopic.Quotient.mk_trans]
    show B (za ((q _).trans _) - za (q _))
      (zb (((q _).trans _).trans _) - zb ((q _).trans _)) = _
    rw [hza.trans, add_sub_cancel_left, hzb.trans (Path.trans _ _), add_sub_cancel_left,
      τ.map_trans, map_mul, Module.End.mul_apply, hB]
    rfl
  obtain ⟨w, hw⟩ := hz₀.exists_boundary_eq_sub hz
  have h0 : Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb)
      (singularChainBoundary X 3 w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := k), ← hF, hδ]
    simp
  rw [hw, map_sub, sub_eq_zero] at h0
  rw [← h0, ← hF]
  exact heq.symm

end Surface

end Goldman

end
