/-
Cycles of surfaces are homologous to cycles whose capped surfaces have annuli.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapChains
import Canon.Lemmas.FurtherNotions.CircleCapping.InjectiveChains
import Canon.Lemmas.FurtherNotions.CircleCapping.LongCaps
import Canon.Lemmas.FurtherNotions.CircleCapping.LongExists
import Canon.Lemmas.StatementNotions.OpenModuli.PartHomology

/-!
# Capping up to homotopy

Long strips and annuli are joined to the identity, so gluing them to the boundaries of surfaces does
not change the homology class of a cycle.  They make the annuli of the capped surfaces constant.

## Main results

* `FurtherNotions.CircleCapping.exists_isThin_isLong`: a path from the identity to long strips and
  annuli.
* `FurtherNotions.CircleCapping.IsCapping.exists_sub_mem_range`: every cycle is homologous to one that
  becomes a chain of surfaces with annuli when it is capped.
-/

open CategoryTheory Simplicial ChainFactorization StatementNotions.OpenModuli OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

open OpenClosedModuli (OrientedFamily openMap)

variable {L : Type u} {α : OpenClosedBoundary L}

/-- Over an interval the identity becomes long strips and annuli. -/
theorem exists_isThin_isLong (α : OpenClosedBoundary L) : ∃ P : OrientedFamily α α 1,
    OrientedFamily.IsThin (.refl α) (P.comap (Fin.succAbove 1)) ∧
      IsLong (P.comap (Fin.succAbove 0)).1 := by
  obtain ⟨P, ⟨h1, h2⟩, h⟩ := exists_isLong α
  have hP : StatementNotions.OpenModuli.OpenClosedFamily.IsThin (.refl α)
      (P.comap (Fin.succAbove 1)) := by
    refine ⟨fun b p => ?_, fun b x => ?_⟩
    · rw [OpenClosedModuli.EndPoint.map_refl]
      exact h1 p.1 b p.2
    · obtain ⟨k, z, hz⟩ := h2 b x
      exact ⟨⟨k, z⟩, hz⟩
  obtain ⟨o, ho⟩ := PairOrientation.exists_isOne (OrientedFamily.forall_mem_outgoingEnds hP)
  obtain ⟨p, hp⟩ := PairOrientation.exists_pull_eq
    (OpenClosedModuli.bijective_total (ModuliSimplex.proj _ P)) o
  exact ⟨⟨P, p⟩, ⟨hP, (congrArg PairOrientation.IsOne hp).mpr ho⟩, h⟩

section Homotopy

variable (S : OpenClosedModuli.OrientedCategory L) {K : Type u} [CommRing K] {d : ℤ}
  {β : OpenClosedBoundary L} {p : (S.hom α α).simplices _⦋1⦌} {q : (S.hom β β).simplices _⦋1⦌}

theorem degree_edge (i : Fin 2) (hp : (S.hom α α).simplices.δ 1 p = S.strip 0 (.refl α)) :
    (S.hom α α).degree ((S.hom α α).simplices.δ i p) = 0 :=
  ((S.hom α α).degree_map (SimplexCategory.δ i) p).trans
    (((S.hom α α).degree_map (SimplexCategory.δ 1) p).symm.trans
      ((congrArg _ hp).trans (S.degree_strip 0 _)))

/-- Composition with vertices that are joined to the identity on both sides does not change the
homology class of a cycle. -/
theorem cross_cross_sub_mem_range (hp : (S.hom α α).simplices.δ 1 p = S.strip 0 (.refl α))
    (hq : (S.hom β β).simplices.δ 1 q = S.strip 0 (.refl β)) {x : (S.hom α β).Chains K d}
    (hx : boundary K d _ x = 0) : (S.comp α β β).cross K d (chain K d ((S.hom β β).simplices.δ 0 q))
      ((S.comp α α β).flip.cross K d (chain K d ((S.hom α α).simplices.δ 0 p)) x) - x ∈
        LinearMap.range (boundary K d _) := by
  refine sub_add_sub_cancel _ _ x ▸ add_mem ((S.comp α β β).cross_sub_mem_range ?_ (fun n x => ?_)
    ?_) ((S.comp α α β).flip.cross_sub_mem_range ?_ (fun n x => ?_) hx)
  · exact ((S.hom β β).degree_map (SimplexCategory.δ 0) q).symm.trans (degree_edge S 0 hq)
  · rw [hq, S.map_strip, S.strip_comp]
  · rw [OrientedPairing.boundary_cross_vertex _ (degree_edge S 0 hp), hx, map_zero]
  · exact ((S.hom α α).degree_map (SimplexCategory.δ 0) p).symm.trans (degree_edge S 0 hp)
  · rw [hp, S.map_strip]
    exact S.comp_strip n x

end Homotopy

variable {δ : OpenClosedBoundary L} {β γ : OpenBoundary L} {w : OrientedFamily γ.1 α 0}
  {e₀ : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g₀ : Fin α.numClosed → EuclideanHalfSpace 2 → w.1.carrier} {a : OrientedFamily δ β.1 0}
  {e : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin β.1.numOpen}
  {g : Fin δ.numClosed → EuclideanHalfSpace 2 → a.1.carrier}

/-- Long strips and annuli before and after a family make the annuli of the capped family
constant. -/
theorem IsCapping.exists_comp_eq_cls (ha : IsCapping a.1 e g) (hw : IsPrecapping w.1 e₀ g₀)
    {s : OrientedFamily α α 0} (hs : IsLong s.1) {t : OrientedFamily δ δ 0} (ht : IsLong t.1)
    {n : ℕ} (θ : ⦋n⦌ ⟶ ⦋0⦌) (x : OrientedFamily α δ n) : ∃ z : OrientedFamily γ.1 β.1 n,
      IsCapped z.1.toOpen (Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k))) ∧
        ((OpenClosedModuli.surfaceCategory L).comp γ.1 δ β.1).toFun n
          (((OpenClosedModuli.surfaceCategory L).hom δ β.1).simplices.map θ.op a.cls)
          (((OpenClosedModuli.surfaceCategory L).comp γ.1 α δ).toFun n
            (((OpenClosedModuli.surfaceCategory L).comp α δ δ).toFun n
              (((OpenClosedModuli.surfaceCategory L).hom δ δ).simplices.map θ.op t.cls)
              (((OpenClosedModuli.surfaceCategory L).comp α α δ).toFun n x.cls
                (((OpenClosedModuli.surfaceCategory L).hom α α).simplices.map θ.op s.cls)))
            (((OpenClosedModuli.surfaceCategory L).hom γ.1 α).simplices.map θ.op w.cls)) =
          z.cls := by
  obtain ⟨w', i₁, j₁, h₁, ho₁⟩ := OrientedFamily.exists_isComposite w s
  obtain ⟨a', i₀, j₀, h₀, ho₀⟩ := OrientedFamily.exists_isComposite t a
  obtain ⟨T, hT⟩ := hw.exists_isLongCapping hs h₁
  obtain ⟨H, hH⟩ := ha.exists_isLongCapping ht h₀
  obtain ⟨Y, Z, i, j, i', j', hY, hZ, hc⟩ := (hH.comap θ.toOrderHom).exists_isCapped
    (hW₀ := isTurnable_of_open (w'.1.comap θ.toOrderHom)) (hT.comap θ.toOrderHom) x.1
  obtain ⟨o, ho⟩ := (OpenClosedModuli.isPairGluing_composite hY).exists_isGlued
    (w'.comap θ.toOrderHom).2 x.2
  obtain ⟨o', ho'⟩ := (OpenClosedModuli.isPairGluing_composite hZ).exists_isGlued o
    (a'.comap θ.toOrderHom).2
  let y : OrientedFamily γ.1 δ n := ⟨Y, o⟩
  refine ⟨⟨Z, o'⟩, hc, ?_⟩
  rw [OpenClosedModuli.OrientedCategory.comp_assoc, OpenClosedModuli.OrientedCategory.comp_assoc,
    ← OpenClosedModuli.OrientedCategory.comp_assoc, ← OrientedPairing.map_toFun,
    ← OrientedPairing.map_toFun, OpenClosedModuli.OrientedFamily.comp_cls ⟨i₀, j₀, h₀, ho₀⟩,
    OpenClosedModuli.OrientedFamily.comp_cls ⟨i₁, j₁, h₁, ho₁⟩, a'.map_cls, w'.map_cls,
    OpenClosedModuli.OrientedFamily.comp_cls (z := y) ⟨i, j, hY, ho⟩]
  exact OpenClosedModuli.OrientedFamily.comp_cls (x := y) ⟨i', j', hZ, ho'⟩

/-- **Capping up to homotopy**: every cycle is homologous to one that becomes a chain of surfaces
with annuli when its closed boundaries are capped. -/
theorem IsCapping.exists_sub_mem_range (ha : IsCapping a.1 e g) (hw : IsPrecapping w.1 e₀ g₀)
    {K : Type u} [Field K] {d : ℤ} {x : ((OpenClosedModuli.surfaceCategory L).hom α δ).Chains K d}
    (hx : boundary K d _ x = 0) : ∃ x', x' - x ∈ LinearMap.range (boundary K d _) ∧
      capChains K d w a x' ∈ LinearMap.range (cappedInclusion K d (γ := γ) (β := β)
        (Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k)))) := by
  obtain ⟨P, hP, hP'⟩ := exists_isThin_isLong δ
  obtain ⟨Q, hQ, hQ'⟩ := exists_isThin_isLong α
  let S := OpenClosedModuli.surfaceCategory L
  let s : Fin α.numClosed ⊕ Fin δ.numClosed → Fin γ.1.numOpen ⊕ Fin β.1.numOpen :=
    Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k))
  let N := LinearMap.range (cappedInclusion K d s)
  have hp : (S.hom δ δ).simplices.δ 1 P.cls = S.strip 0 (.refl δ) :=
    (P.map_cls _).trans (OrientedFamily.strip_eq hP).symm
  have hq : (S.hom α α).simplices.δ 1 Q.cls = S.strip 0 (.refl α) :=
    (Q.map_cls _).trans (OrientedFamily.strip_eq hQ).symm
  refine ⟨_, cross_cross_sub_mem_range S hq hp hx, (Submodule.Quotient.mk_eq_zero N).1
    (LinearMap.congr_fun (f := N.mkQ ∘ₗ capChains K d w a ∘ₗ (S.comp α δ δ).cross K d _ ∘ₗ
      (S.comp α α δ).flip.cross K d _) (g := 0) (chains_ext fun {n} σ =>
        (Submodule.Quotient.mk_eq_zero N).2 ?_) x)⟩
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
  let θ := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  obtain ⟨z, hz, h⟩ := ha.exists_comp_eq_cls hw hQ' hP' θ x
  have hz' : (openMap γ β).toFun n z.cls ∈
      (cappedPart (SurfaceFamily.detOrientationTheory L) s).obj (Opposite.op ⦋n⦌) := by
    rw [OpenClosedModuli.openMap_cls]
    exact ⟨⟨z.1.toOpen, _⟩, ⟨hz.isThick, fun _ => hz⟩, rfl⟩
  have h0 : chain K d ((openMap γ β).toFun n z.cls) ∈ N :=
    ⟨chain K d ⟨_, hz'⟩, Hom.mapChains_chain _ _⟩
  have hP₀ : (S.hom δ δ).simplices.δ 0 P.cls = (P.comap (Fin.succAbove 0)).cls := P.map_cls _
  have hQ₀ : (S.hom α α).simplices.δ 0 Q.cls = (Q.comap (Fin.succAbove 0)).cls := Q.map_cls _
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    OrientedPairing.cross_vertex_left _ _ (degree_edge S 0 hq) _ θ,
    OrientedPairing.cross_vertex_left _ _ (degree_edge S 0 hp) _ θ, hP₀, hQ₀]
  refine Set.mem_of_eq_of_mem ((congrArg (fun x => (openMap γ β).mapChains K d
    ((S.comp γ.1 δ β.1).cross K d _ x)) ((S.comp γ.1 α δ).cross_vertex_right _ w.cls θ)).trans
      (congrArg ((openMap γ β).mapChains K d) ((cross_vertex (S.comp γ.1 δ β.1) a.cls _ θ).trans
        (congrArg (_ • chain K d ·) h)))) ?_
  rw [LinearMap.map_smul_of_tower, Hom.mapChains_chain]
  exact N.smul_of_tower_mem _ h0

end FurtherNotions.CircleCapping
