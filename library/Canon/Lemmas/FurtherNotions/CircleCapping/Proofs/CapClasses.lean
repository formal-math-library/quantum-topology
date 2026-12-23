/-
Composition with capping surfaces on classes of families.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapChains
import Canon.Lemmas.FurtherNotions.CircleCapping.InjectiveChains
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.PrecapClasses
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.PrecutOff
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Rims
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Unique
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Sieves

/-!
# Composition with capping surfaces on classes

## Main results

* `FurtherNotions.CircleCapping.IsCapping.injective_comp`
* `FurtherNotions.CircleCapping.exists_capClass`
-/

open CategoryTheory ChainFactorization Function Set Simplicial StatementNotions.OpenModuli
open OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

open OpenClosedModuli (OrientedFamily openMap openClass bijective_openClass)

variable {L : Type u} {α δ : OpenClosedBoundary L} {β γ : OpenBoundary L} {n : ℕ}
  {a : OrientedFamily δ β.1 0} {e : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin β.1.numOpen}
  {g : Fin δ.numClosed → EuclideanHalfSpace 2 → a.1.carrier}

/-- Oriented families are isomorphic if they are so after capping. -/
theorem IsCapping.isIso_of_isComposite (ha : IsCapping a.1 e g) (θ : Fin (n + 1) → Fin (0 + 1))
    {x x' : OrientedFamily α δ n} {z z' : OrientedFamily α β.1 n}
    (h : x.IsComposite (a.comap θ) z) (h' : x'.IsComposite (a.comap θ) z') (hz : z.IsIso z') :
    x.IsIso x' := by
  obtain ⟨i, j, h, H⟩ := h
  obtain ⟨i', j', h', H'⟩ := h'
  obtain ⟨φ, hφ, Hφ⟩ := OrientedFamily.isIso_iff.1 hz
  obtain ⟨ψ, hψ, e₁, e₂⟩ := ha.exists_isIso θ h h' hφ
  have hp := OrientedFamily.isPairIso_totalMap hψ
  have Hψ : PairOrientation.IsPullback (totalMap hψ.isEmbeddingFamily)
    (x'.2.pull _ hp.mapsTo hp.bijective) x'.2 := ⟨hp.mapsTo, hp.bijective, rfl⟩
  have key := (OpenClosedModuli.isPairGluing_composite h').isGlued_of_isPullback
    (OpenClosedModuli.isPairGluing_composite h) (u := totalMap hψ.isEmbeddingFamily) (v := .id _)
    (fun q => Prod.ext rfl (e₁ q.1 q.2)) (fun q => Prod.ext rfl (e₂ q.1 q.2)) Hψ
    (PairOrientation.isPullback_of_eq_id (fun _ => rfl) _) Hφ H'
  refine OrientedFamily.isIso_iff.2 ⟨ψ, hψ, ?_⟩
  rwa [← (OpenClosedModuli.isPairGluing_composite h).eq_left_of_isGlued key H]

/-- Composition with a capping surface is injective on classes. -/
theorem IsCapping.injective_comp (ha : IsCapping a.1 e g) (θ : ⦋n⦌ ⟶ ⦋0⦌)
    (α : OpenClosedBoundary L) :
    Injective (((OpenClosedModuli.surfaceCategory L).comp α δ β.1).toFun n
      (((OpenClosedModuli.surfaceCategory L).hom δ β.1).simplices.map θ.op a.cls)) := by
  intro σ σ' h
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
  obtain ⟨x', rfl⟩ := OrientedFamily.cls_surjective σ'
  obtain ⟨z, hz⟩ := OrientedFamily.exists_isComposite x (a.comap θ.toOrderHom)
  obtain ⟨z', hz'⟩ := OrientedFamily.exists_isComposite x' (a.comap θ.toOrderHom)
  rw [OpenClosedModuli.OrientedFamily.map_cls, OpenClosedModuli.OrientedFamily.comp_cls hz,
    OpenClosedModuli.OrientedFamily.comp_cls hz'] at h
  exact OpenClosedModuli.OrientedFamily.cls_eq_cls.2
    (ha.isIso_of_isComposite _ hz hz' (OpenClosedModuli.OrientedFamily.cls_eq_cls.1 h))

/-- The class of an open surface that is capped on both sides. -/
def capClass (w : OrientedFamily γ.1 α 0) (a : OrientedFamily δ β.1 0)
    (σ : ((OpenClosedModuli.surfaceCategory L).hom α δ).simplices _⦋n⦌) :
    ((surfaceCategory L).hom γ β).simplices _⦋n⦌ :=
  openClass (((OpenClosedModuli.surfaceCategory L).comp γ.1 δ β.1).toFun n
    (((OpenClosedModuli.surfaceCategory L).hom δ β.1).simplices.map
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op a.cls)
    (((OpenClosedModuli.surfaceCategory L).comp γ.1 α δ).toFun n σ
      (((OpenClosedModuli.surfaceCategory L).hom γ.1 α).simplices.map
        (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op w.cls)))

variable {w : OrientedFamily γ.1 α 0} {e₀ : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g₀ : Fin α.numClosed → EuclideanHalfSpace 2 → w.1.carrier}

theorem capClass_cls {x : OrientedFamily α δ n} {y : OrientedFamily γ.1 δ n}
    {z : OrientedFamily γ.1 β.1 n} (hy : (w.comap fun _ => 0).IsComposite x y)
    (hz : y.IsComposite (a.comap fun _ => 0) z) : capClass w a x.cls = z.toOpen.cls := by
  rw [capClass, OpenClosedModuli.OrientedFamily.map_cls, OpenClosedModuli.OrientedFamily.map_cls]
  refine (congrArg openClass ?_).trans (OpenClosedModuli.openClass_cls z)
  exact (congrArg _ (OpenClosedModuli.OrientedFamily.comp_cls hy)).trans
    (OpenClosedModuli.OrientedFamily.comp_cls hz)

section Chains

variable {K : Type u} [Field K] {d : ℤ}

theorem capChains_chain (σ : ((OpenClosedModuli.surfaceCategory L).hom α δ).simplices _⦋n⦌) :
    capChains K d w a (chain K d σ) =
      (d * a.1.degree * n).negOnePow • chain K d (capClass w a σ) := by
  let S := OpenClosedModuli.surfaceCategory L
  let θ := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  refine (congrArg (fun x => (openMap γ β).mapChains K d ((S.comp γ.1 δ β.1).cross K d _ x))
    ((S.comp γ.1 α δ).cross_vertex_right σ w.cls θ)).trans ?_
  refine (congrArg ((openMap γ β).mapChains K d) (cross_vertex _ _ _ θ)).trans ?_
  rw [LinearMap.map_smul_of_tower, OpenClosedModuli.OrientedFamily.degree_cls, Hom.mapChains_chain]
  rfl

theorem injective_capChains (hw : IsPrecapping w.1 e₀ g₀) (ha : IsCapping a.1 e g) :
    Injective (capChains K d w a) := by
  have h := (openMap γ β).bijective_mapChains (fun n => bijective_openClass) (K := K) (d := d)
  exact h.1.comp ((injective_cross _ _ fun n => ha.injective_comp _ _).comp
    (injective_flip_cross _ _ fun n => hw.injective_comp _ _))

end Chains

/-- The part `A` consists of the surfaces whose capped boundaries are alone on their boundary
circles, with a free boundary elsewhere if they are outgoing. -/
def IsCapPart (e₀ : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen)
    (e : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin β.1.numOpen)
    (A : ((surfaceCategory L).hom γ β).Part) : Prop :=
  ∀ {n : ℕ} (z : StatementNotions.OpenModuli.OrientedFamily γ β n), A.mem z.cls ↔
    z.1.toOpen.HasRims (range fun k => e (.inl k)) ∧
      ∀ k, z.1.toOpen.next (.inl (e₀ (.inl k))) = .inl (e₀ (.inl k))

variable {A : ((surfaceCategory L).hom γ β).Part}

theorem IsCapPart.mem_capClass (hA : IsCapPart e₀ e A) (hw : IsPrecapping w.1 e₀ g₀)
    (ha : IsCapping a.1 e g) (σ : ((OpenClosedModuli.surfaceCategory L).hom α δ).simplices _⦋n⦌) :
    A.mem (capClass w a σ) := by
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
  obtain ⟨y, hy⟩ := OrientedFamily.exists_isComposite (w.comap fun _ => 0) x
  obtain ⟨z, hz⟩ := OrientedFamily.exists_isComposite y (a.comap fun _ => 0)
  rw [capClass_cls hy hz, hA]
  obtain ⟨i, j, hy, -⟩ := hy
  obtain ⟨i', j', hz, -⟩ := hz
  exact ⟨ha.hasRims _ hz, hw.next_eq (fun _ => 0) (hz.left.1.1.comp hy.left.1.1) fun k b z =>
    (hz.incoming k b z).trans (congrArg (i' b) (hy.incoming k b z))⟩

/-- Families with annuli at the capped boundaries are capped. -/
theorem IsCapPart.exists_capClass (hA : IsCapPart e₀ e A) (hw : IsPrecapping w.1 e₀ g₀)
    (ha : IsCapping a.1 e g) {τ : ((surfaceCategory L).hom γ β).simplices _⦋n⦌} (hτ : A.mem τ)
    (h : τ ∈ (cappedPart (SurfaceFamily.detOrientationTheory L)
      (Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k)))).obj (.op ⦋n⦌)) :
    ∃ σ, capClass w a σ = τ := by
  obtain ⟨⟨X, o⟩, ⟨-, hX⟩, rfl⟩ := h
  obtain ⟨hr, he⟩ := (hA ⟨X.toOpenClosed, o⟩).1 hτ
  obtain ⟨x, y, i, j, i', j', hy, hz⟩ := IsCapped.exists_isComposite (Z := X.toOpenClosed)
    (hX (Sum.rec he fun k => hr.next_eq _ ⟨k, rfl⟩)) hr hw ha fun _ => 0
  obtain ⟨p, rfl⟩ := OpenClosedModuli.openOrientation_surjective X.toOpenClosed o
  obtain ⟨q, hq⟩ := (OpenClosedModuli.isPairGluing_composite hz).exists_isGlued_left
    (a.comap fun _ => 0).2 p
  obtain ⟨r, hr⟩ := (OpenClosedModuli.isPairGluing_composite hy).exists_isGlued_right
    (w.comap fun _ => 0).2 q
  exact ⟨_, capClass_cls (x := ⟨x, r⟩) (y := ⟨y, q⟩) (z := ⟨X.toOpenClosed, p⟩) ⟨i, j, hy, hr⟩
    ⟨i', j', hz, hq⟩⟩

end FurtherNotions.CircleCapping
