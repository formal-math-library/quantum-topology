/-
The Picard 2-group as a pullback of a path fibration.
-/
import Canon.Lemmas.AlgebraicTopology.CocyclePullback
import Canon.Lemmas.FurtherTheory.FourthInvariant.KInvariant
import Canon.Lemmas.FurtherTheory.FourthInvariant.ProjectionFibration
import Canon.Lemmas.TensorCat.Picard.Nerve.Prescribe
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# `BPic(C)` as a pullback of the path fibration over `K(k^×, 4)`

* `FurtherTheory.FourthInvariant.isFourthKInvariant_iff_exists_rlp`: a class is the k-invariant
  exactly when a trivial Kan fibration over `BAut^br(C)`, the identity on `k^×`, goes from `BPic(C)`
  to the pullback of the path fibration along a cocycle of that class.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory Simplicial Opposite

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {hC : HasTrivialMugerCenter C.carrier}

variable (C) in
/-- The pullback of the path fibration over `K(k^×, 4)` to `BAut^br(C)` along a cocycle. -/
abbrev pathPullback (c : Cochain (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4) :
    SSet.{w + 2} :=
  SSet.cocyclePullback.{w, w + 2}
    (X := SSet.uliftFunctor.{w + 2}.obj (classifyingSSet (BraidedAutGroupoid k C.carrier)))
    fun x => c x.down

/-- A cochain that grows with the associativity isomorphisms gives a trivial Kan fibration. -/
theorem rlp_lift {c : Cochain (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4}
    {u : (sectorClass hC).Simplex (Fin 4) → Additive kˣ}
    (hc : ∀ x : (sectorClass hC).sSet _⦋4⦌,
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u ((sectorClass hC).sSet.δ i x) = c (projection x))
    (hu : ∀ (x y : (sectorClass hC).Simplex (Fin 4)) β, x.toPre = y.toPre.rescale β →
      u x = u y + Additive.ofMul (β 0 1 2 3)) :
    SSet.modelCategoryQuillen.I.rlp
      (SSet.cocyclePullback.lift (projectionMap hC) u hc : _ ⟶ pathPullback C c) := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {g y} sq => ?_⟩
  obtain ⟨⟨⟨b⟩, w, hw⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective y
  let Q := BimodClass.PartialSimplex.ofHom g
  have hQ {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : Q.Mem f) :=
    congrArg (fun φ => φ.app (op ⦋m⦌) ⟨SSet.stdSimplex.objMk f, hf⟩) sq.w
  have hQ₁ {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : Q.Mem f) :
      projection (Q.simplex f hf) = b.pullback f :=
    congrArg (fun z => z.base.down) (hQ f hf)
  have hQ₂ {m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (hf : Q.Mem f) (h : Fin 4 →o Fin (m + 1)) :
      u ((Q.simplex f hf).pullback _ h) = w (SimplexCategory.mkHom (f.comp h)) :=
    congrFun (congrArg SSet.CocyclePullbackSimplex.cochain (hQ f hf)) (SimplexCategory.mkHom h)
  obtain ⟨x, rfl, hx⟩ := exists_projection_frameExtends Q b hQ₁
  obtain ⟨y, hy, hy'⟩ := BimodClass.Simplex.exists_cochain_eq hu x
    (fun f => w (SimplexCategory.mkHom f)) fun f =>
      (hw (SimplexCategory.mkHom f)).trans (hc (x.pullback _ f)).symm
  refine ⟨⟨⟨SSet.yonedaEquiv.symm y,
    BimodClass.PartialSimplex.ι_comp_symm_eq_of_extends g fun {m} f hf => ?_, ?_⟩⟩⟩
  · exact BimodClass.Simplex.eq_of_cochain hu
      ((congrArg (fun z => z.pullback f) hy).trans (hx f hf))
      fun h => (hy' (f.comp h)).trans (hQ₂ f hf h).symm
  · exact (SSet.yonedaEquiv_symm_comp (X := (sectorClass hC).sSet) y _).trans
      (congrArg SSet.yonedaEquiv.symm (SSet.CocyclePullbackSimplex.ext
        (congrArg ULift.up (projection_eq_mk hy fun p q => (isProduct_triangle x p q).2))
        (funext fun f => hy' f.toOrderHom)))

/-- **The k-invariant makes `BPic(C)` a pullback of the path fibration** over `K(k^×, 4)`.  A class is
the k-invariant exactly when there is a trivial Kan fibration from `BPic(C)` to the pullback along a
cocycle of that class, over `BAut^br(C)`, which is the identity on `k^×`. -/
theorem isFourthKInvariant_iff_exists_rlp (hC : HasTrivialMugerCenter C.carrier)
    {κ : classifyingCohomology (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4} :
    IsFourthKInvariant C κ ↔
      ∃ (c : (coboundary (BraidedAutGroupoid k C.carrier) (Additive kˣ) 4).ker)
        (p : (sectorClass hC).sSet ⟶ pathPullback C c.1),
        classifyingCohomology.mk c = κ ∧
          p ≫ SSet.cocyclePullback.fst _ = projectionMap hC ∧
          (∀ (x : (sectorClass hC).Simplex (Fin 4)) (z : kˣ),
            (p.app (op ⦋3⦌) (x.scale z)).cochain (𝟙 _) =
              (p.app (op ⦋3⦌) x).cochain (𝟙 _) + Additive.ofMul z) ∧
          SSet.modelCategoryQuillen.I.rlp p := by
  constructor
  · intro h
    obtain ⟨S, ⟨t⟩⟩ := AutSectors.exists_identifications hC
    obtain ⟨a⟩ := t.nonempty_associators
    obtain ⟨c, hc⟩ := AutSectors.exists_cocycle a
    obtain ⟨u, hu, hu'⟩ := AutSectors.exists_topCochain hC a hc
    exact ⟨c, SSet.cocyclePullback.lift (projectionMap hC) u hu,
      (AutSectors.isFourthKInvariant hc).unique h, rfl, fun x z => hu' (x.scale z) x _ rfl,
      rlp_lift hu hu'⟩
  · rintro ⟨c, p, hc, hp, hz, -⟩
    refine ⟨hC, c, fun x => (p.app (op ⦋3⦌) x).cochain (𝟙 _), hc, fun x => ?_, hz⟩
    have hb : (p.app (op ⦋4⦌) x).base = ⟨projection x⟩ :=
      congrArg (fun q => q.app (op ⦋4⦌) x) hp
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
      (((p.app (op ⦋4⦌) x).coboundary_cochain (𝟙 _)).trans (congrArg (fun b => c.1 b.down) hb))
    exact congrFun (congrArg SSet.CocyclePullbackSimplex.cochain
      (NatTrans.naturality_apply p (SimplexCategory.δ i).op x)) (𝟙 _)

end FurtherTheory.FourthInvariant

end
