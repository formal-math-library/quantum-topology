/-
Coordinates and winding of the loops at the crossings of curves.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.CrossingFormulas

/-!
# Coordinates of sums over crossings

A coordinate of a pair of classes, its behaviour on finite sums, and the winding of the loop that
runs round one curve and back round another.

## Main results

* `FurtherTheory.GoldmanTuraev.trivialPairs_le_ker_pairCoord`: pairs with a trivial loop have no
  coordinate at two non-trivial classes.
* `FurtherTheory.GoldmanTuraev.finsum_coord_nonneg`: a coordinate of a sum of non-negative terms.
* `FurtherTheory.GoldmanTuraev.winding_reverse_product`: the winding of such a loop.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev

variable (K : Type*) [Field K] {n : ℕ} {P : PlanarSurface n}

/-- The coordinate of a pair of loops at two classes. -/
def pairCoord (A B : Goldman.FreeLoopClass P.carrier) :
    LoopModule K P ⊗[K] LoopModule K P →ₗ[K] K :=
  TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (Finsupp.lapply A) (Finsupp.lapply B))

theorem pairCoord_tmul (A B : Goldman.FreeLoopClass P.carrier) (u v : LoopModule K P) :
    pairCoord K A B (u ⊗ₜ[K] v) = u A * v B := by
  simp [pairCoord]

theorem pairCoord_single (A B u v : Goldman.FreeLoopClass P.carrier) [DecidablePred (u = ·)]
    [DecidablePred (v = ·)] :
    pairCoord K A B (loopGen K P u ⊗ₜ[K] loopGen K P v) =
      (if u = A then 1 else 0) * (if v = B then 1 else 0) := by
  classical
  rw [pairCoord_tmul, loopGen, loopGen, Finsupp.single_apply, Finsupp.single_apply]

/-- Pairs with a trivial loop have no coordinate at two non-trivial classes. -/
theorem trivialPairs_le_ker_pairCoord {A B : Goldman.FreeLoopClass P.carrier}
    (hA : A ≠ P.classOf 1) (hB : B ≠ P.classOf 1) :
    trivialPairs K P ≤ LinearMap.ker (pairCoord K A B) := by
  refine Submodule.span_le.2 ?_
  rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, pairCoord_tmul, trivialLoop, loopGen,
      Finsupp.single_eq_of_ne hA, Finsupp.single_eq_of_ne hB, mul_zero, zero_mul]

/-- Equal images among pairs modulo trivial ones have equal coordinates. -/
theorem pairCoord_eq_of_mkQ_eq {A B : Goldman.FreeLoopClass P.carrier}
    (hA : A ≠ P.classOf 1) (hB : B ≠ P.classOf 1)
    {u v : LoopModule K P ⊗[K] LoopModule K P}
    (h : (trivialPairs K P).mkQ u = (trivialPairs K P).mkQ v) :
    pairCoord K A B u = pairCoord K A B v := by
  have hm := trivialPairs_le_ker_pairCoord K hA hB ((Submodule.Quotient.eq _).1 h)
  rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at hm

/-- If a skew pair of classes is not trivial modulo trivial loops, its two classes are non-trivial
and different, and it has coordinates `1` and `-1`. -/
theorem skewPair_facts {A B : Goldman.FreeLoopClass P.carrier}
    {v : LoopModule K P ⊗[K] LoopModule K P}
    (hv : v = loopGen K P A ⊗ₜ[K] loopGen K P B - loopGen K P B ⊗ₜ[K] loopGen K P A)
    (h : v ∉ trivialPairs K P) :
    A ≠ P.classOf 1 ∧ B ≠ P.classOf 1 ∧ A ≠ B ∧
      pairCoord K A B v = 1 ∧ pairCoord K B A v = -1 := by
  classical
  have hA : A ≠ P.classOf 1 := fun e => h <| by
    rw [hv, e]
    exact sub_mem (Submodule.subset_span (.inl ⟨_, rfl⟩)) (Submodule.subset_span (.inr ⟨_, rfl⟩))
  have hB : B ≠ P.classOf 1 := fun e => h <| by
    rw [hv, e]
    exact sub_mem (Submodule.subset_span (.inr ⟨_, rfl⟩)) (Submodule.subset_span (.inl ⟨_, rfl⟩))
  have hAB : A ≠ B := fun e => h <| by rw [hv, e, sub_self]; exact zero_mem _
  refine ⟨hA, hB, hAB, ?_, ?_⟩ <;> simp [hv, pairCoord_single, hAB, hAB.symm]

/-- A linear form that is non-negative on each term is non-negative on the sum. -/
theorem finsum_coord_nonneg {ι M : Type*} [AddCommGroup M] [Module ℚ M] (f : M →ₗ[ℚ] ℚ)
    (g : ι → M) (h : ∀ i, 0 ≤ f (g i)) : 0 ≤ f (∑ᶠ i, g i) :=
  finsum_induction (fun m => 0 ≤ f m) (map_zero f).ge
    (fun a b ha hb => (map_add f a b).symm ▸ add_nonneg ha hb) h

/-- A linear form that kills each term kills the sum. -/
theorem finsum_coord_zero {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] R) (g : ι → M) (h : ∀ i, f (g i) = 0) : f (∑ᶠ i, g i) = 0 :=
  finsum_induction (fun m => f m = 0) (map_zero f)
    (fun a b ha hb => by rw [map_add, ha, hb, add_zero]) h

omit K in
/-- The free class in the surface of a based loop of the interior. -/
theorem interiorClass_circleMapOfLoop {p : P.openPart} (L : Path p p) :
    interiorClass (Goldman.circleMapOfLoop L) =
      Goldman.freeClassOf (.mk (L.map P.inclusion.continuous)) :=
  Goldman.mk_eq_freeClassOf _ _ fun t => congrArg P.inclusion (Goldman.circleMapOfLoop_exp L t)

/-- **Winding of a reversed product.** Under a homomorphism to a commutative group the loop that
runs round `α` and then back round `β` goes to the quotient of the values of the two curves. -/
theorem winding_reverse_product {G : Type*} [CommGroup G] (φ : P.Pi →* G)
    (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (s t : Circle) (h : α s = β t) {g a b : P.Pi}
    (hg : P.classOf g = interiorClass (Goldman.circleMapOfLoop
      ((Goldman.loopFrom α s).trans ((Goldman.loopFrom β t).cast h h).symm)))
    (ha : P.classOf a = interiorClass ⟨α, α.contMDiff.continuous⟩)
    (hb : P.classOf b = interiorClass ⟨β, β.contMDiff.continuous⟩) :
    φ g = φ a * (φ b)⁻¹ := by
  have key : ∀ x y : P.Pi, P.classOf x = P.classOf y → φ x = φ y := fun x y e => by
    obtain ⟨c, rfl⟩ := exists_eq_conj_of_classOf_eq e
    simp
  have hclass : ∀ (γ : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (u : Circle),
      interiorClass (Goldman.circleMapOfLoop (Goldman.loopFrom γ u)) =
        interiorClass ⟨γ, γ.contMDiff.continuous⟩ := fun γ u =>
    Quotient.sound ((ContinuousMap.Homotopic.refl P.inclusion).comp
      (Quotient.exact (Goldman.freeClassOf_loopFrom γ u)))
  have hconn : JoinedIn P.carrier P.basePoint.1 (P.inclusion (α s)).1 :=
    (P.isPathConnected_carrier).joinedIn _ P.basePoint.2 _ (P.inclusion (α s)).2
  let q : Path P.basePoint (P.inclusion (α s)) :=
    (hconn.joined_subtype).somePath
  let based : Path (α s) (α s) → P.Pi := fun L => .op (FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk q).trans (.mk (L.map P.inclusion.continuous))).trans
      (Path.Homotopic.Quotient.mk q).symm))
  have hbased : ∀ L, P.classOf (based L) = interiorClass (Goldman.circleMapOfLoop L) := fun L => by
    rw [interiorClass_circleMapOfLoop]
    exact Goldman.freeClassOf_conj (S := P.carrier) (Path.Homotopic.Quotient.mk q)
      (Path.Homotopic.Quotient.mk (L.map P.inclusion.continuous))
  have hmul : ∀ L M, based (L.trans M.symm) = based L * (based M)⁻¹ := fun L M => by
    have e : ∀ (x : Path.Homotopic.Quotient P.basePoint (P.inclusion (α s)))
        (l m : Path.Homotopic.Quotient (P.inclusion (α s)) (P.inclusion (α s))),
        (x.trans (l.trans m.symm)).trans x.symm =
          ((x.trans l).trans x.symm).trans ((x.trans m).trans x.symm).symm := fun x l m => by
      induction x using Path.Homotopic.Quotient.ind with | mk x =>
      induction l using Path.Homotopic.Quotient.ind with | mk l =>
      induction m using Path.Homotopic.Quotient.ind with | mk m =>
      simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        Path.trans_symm, Path.symm_symm]
      simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk x).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    refine congrArg (fun z => MulOpposite.op (FundamentalGroup.fromPath z)) ?_
    rw [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    exact e _ _ _
  have hcast : interiorClass (Goldman.circleMapOfLoop ((Goldman.loopFrom β t).cast h h)) =
      interiorClass ⟨β, β.contMDiff.continuous⟩ := by
    rw [← hclass β t]
    rfl
  rw [key g _ (hg.trans (hbased _).symm), hmul, map_mul, map_inv,
    key (based (Goldman.loopFrom α s)) a (((hbased _).trans (hclass α s)).trans ha.symm),
    key (based ((Goldman.loopFrom β t).cast h h)) b (((hbased _).trans hcast).trans hb.symm)]

end FurtherTheory.GoldmanTuraev

end
