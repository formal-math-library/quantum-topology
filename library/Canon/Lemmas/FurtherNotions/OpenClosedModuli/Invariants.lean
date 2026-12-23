/-
Invariants of surfaces with open and closed boundaries as linear maps on chains.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Laws
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CollarPieces
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Invariants

/-!
# Invariants of surfaces with open and closed boundaries

A function on oriented surfaces is a linear map on the chains on their moduli spaces.  So different
identifications of boundary types give different chains.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_functional`
* `FurtherNotions.OpenClosedModuli.thin_injective`
-/

open CategoryTheory Simplicial ChainFactorization Function StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions OrientedSimplicialSet SurfaceChains PairOrientation
open FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily (inPoint outPoint outPoint_injective)

variable {L K : Type u} [CommRing K] {d e : ℤ} {α β : OpenClosedBoundary L}

/-- A function on oriented surfaces as a linear map on chains.  If it does not change in families,
it vanishes on boundaries. -/
theorem exists_functional (s : OrientedFamily α β 0 → K) (hs : ∀ x y, x.IsIso y → s x = s y)
    (hneg : ∀ x : OrientedFamily α β 0, s ⟨x.1, -x.2⟩ = ((d.negOnePow : ℤ) : K) * s x) :
    ∃ φ : SurfaceChains (det K d α β) →ₗ[K] K, (∀ x, φ (surfaceChain (ofOriented x)) = s x) ∧
      ((∀ x : OrientedFamily α β 1, s (x.comap (Fin.succAbove 0)) = s (x.comap (Fin.succAbove 1))) →
        ∀ c, φ (SurfaceChains.boundary (det K d α β) c) = 0) := by
  let t : ∀ n : ℕ, ((surfaceCategory L).hom α β).simplices _⦋n⦌ → K := fun n =>
    match n with
    | 0 => fun σ => s (surjInv OrientedFamily.cls_surjective σ)
    | _ + 1 => fun _ => 0
  have ht : ∀ x : OrientedFamily α β 0, t 0 x.cls = s x := fun x =>
    hs _ _ (OrientedFamily.cls_eq_cls.1 (surjInv_eq OrientedFamily.cls_surjective x.cls))
  let ψ : ((surfaceCategory L).hom α β).Chains K d →ₗ[K] K :=
    OrientedSimplicialSet.lift t (fun n σ => by
      cases n with
      | zero =>
        obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
        rw [OrientedFamily.reverse_cls, ht, ht, hneg, smul_eq_mul]
      | succ n => exact (smul_zero _).symm) fun n σ h => by
      cases n with
      | zero => simp at h
      | succ n => rfl
  have hψ : ∀ {n : ℕ} (x : OrientedFamily α β n),
      ψ (classEquiv K d α β (surfaceChain (ofOriented x))) = t n x.cls := fun x =>
    (congrArg ψ (toClassChains_ofOriented x)).trans (lift_chain _ _ _ _)
  refine ⟨ψ ∘ₗ (classEquiv K d α β).toLinearMap, fun x => (hψ x).trans (ht x), fun hpath c => ?_⟩
  refine LinearMap.congr_fun
    (f := (ψ ∘ₗ (classEquiv K d α β).toLinearMap) ∘ₗ SurfaceChains.boundary (det K d α β))
    (g := 0) (hom_ext_ofOriented fun {n} x => ?_) c
  refine (congrArg ψ ((classEquiv_boundary _).trans
    (congrArg _ (toClassChains_ofOriented x)))).trans ?_
  rw [boundary_chain]
  match n, x with
  | 0, x => exact map_zero _
  | 1, x =>
    have h : ∀ σ, ψ (chain K d σ) = t 0 σ := fun σ => lift_chain _ _ _ σ
    have hδ : ∀ i : Fin 2, ((surfaceCategory L).hom α β).simplices.δ i x.cls =
        (x.comap (Fin.succAbove i)).cls := fun i => OrientedFamily.map_cls (SimplexCategory.δ i) x
    rw [OrientedSimplicialSet.faceSum, map_sum, Fin.sum_univ_two, map_smul, map_smul, h, h, hδ, hδ,
      ht, ht, hpath x]
    simp
  | n + 2, x =>
    rw [OrientedSimplicialSet.faceSum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    exact smul_eq_zero_of_right _ (lift_chain _ _ _ _)

/-- With even powers as coefficients, the chain of a surface is no boundary. -/
theorem boundary_ne_surfaceChain_of_even (hd : Even d) {x : TwistedSimplex (det K d α β) 0 e}
    {o : PairOrientation (outgoingEnds x.1)} {r : K} (h : line x = r • o.power K d) (hr : r ≠ 0)
    (c : SurfaceChains (det K d α β)) :
    SurfaceChains.boundary (det K d α β) c ≠ surfaceChain x := fun hc => hr <| by
  obtain ⟨φ, hφ, h0⟩ := exists_functional (α := α) (β := β) (d := d) (fun _ => (1 : K))
    (fun _ _ _ => rfl) fun _ => by simp [Int.negOnePow_even d hd]
  have h1 := (congrArg φ hc).symm.trans (h0 (fun _ => rfl) c)
  rwa [surfaceChain_eq_smul x h, map_smul, hφ, smul_eq_mul, mul_one] at h1

/-- Oriented thin surfaces are the chain of their identification. -/
theorem surfaceChain_ofOriented_of_isThin {e : BoundaryIso α β} {x : OrientedFamily α β 0}
    (h : OrientedFamily.IsThin e x) : surfaceChain (ofOriented x) = thin K d e :=
  (classEquiv K d α β).injective ((toClassChains_ofOriented x).trans
    ((congrArg (chain K d) ((surfaceSystem L).strip_eq h).symm).trans (classEquiv_thin e).symm))

/-- Different identifications of boundaries give different chains. -/
theorem thin_injective [Nontrivial K] :
    Injective (thin K d : BoundaryIso α β → SurfaceChains (det K d α β)) := fun e e' he => by
  classical
  obtain ⟨x, hx⟩ := OrientedFamily.exists_isThin 0 e
  obtain ⟨y, hy⟩ := OrientedFamily.exists_isThin 0 e'
  let Q : OpenClosedFamily α β 0 → Prop := fun X => ∀ b p, outPoint X b (p.map e) = inPoint X b p
  let s : OrientedFamily α β 0 → K := fun x =>
    if Q x.1 then if x.2.IsOne then 1 else if (-x.2).IsOne then ((d.negOnePow : ℤ) : K) else 0
    else 0
  have hs : ∀ x y, x.IsIso y → s x = s y := fun x y h => by
    obtain ⟨φ, hφ, H⟩ := OrientedFamily.isIso_iff.1 h
    have hQ : Q x.1 ↔ Q y.1 := by
      refine forall_congr' fun b => forall_congr' fun p => ?_
      rw [← (hφ.injective b).eq_iff]
      exact (congrArg₂ (· = ·) (hφ.outgoing _ b _) (hφ.incoming _ b _)).to_iff
    simp only [s, hQ, H.isOne_iff, H.neg.isOne_iff]
  have hneg : ∀ x : OrientedFamily α β 0, s ⟨x.1, -x.2⟩ = ((d.negOnePow : ℤ) : K) * s x := by
    rintro ⟨X, o⟩
    by_cases hQ : Q X
    · by_cases h : o.IsOne
      · simp [s, hQ, h, h.not_neg, PairOrientation.neg_neg]
      · by_cases h' : (-o).IsOne
        · simp only [s, hQ, h, h', if_true, if_false]
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        · simp [s, h, h', PairOrientation.neg_neg]
    · simp [s, hQ]
  obtain ⟨φ, hφ, -⟩ := exists_functional (d := d) s hs hneg
  have h1 := (hφ x).symm.trans ((congrArg φ ((surfaceChain_ofOriented_of_isThin hx).trans
    (he.trans (surfaceChain_ofOriented_of_isThin hy).symm))).trans (hφ y))
  have hy1 : Q y.1 := by
    by_contra hQ
    simp only [s, if_pos hx.2, if_neg hQ] at h1
    rw [if_pos hx.1.1] at h1
    exact one_ne_zero h1
  have hp : ∀ p : EndPoint α, p.map e = p.map e' := fun p =>
    outPoint_injective y.1 ((ExtendedSimplex.chart 0).symm 0)
      ((hy1 _ p).trans (hy.1.1 _ p).symm)
  refine BoundaryIso.ext_apply (fun c => ?_) fun o => ?_
  · obtain ⟨z⟩ := nonempty_collar (o := α.numOpen) c
    exact congrArg Fin.val (Sum.inl_injective (congrArg Sigma.fst (hp ⟨.inl c, z⟩)))
  · obtain ⟨z⟩ : Nonempty halfAnnulus := inferInstance
    exact congrArg Fin.val (Sum.inr_injective (congrArg Sigma.fst (hp ⟨.inr o, z⟩)))

end FurtherNotions.OpenClosedModuli

end
