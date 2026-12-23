/-
The exceptional fibres inside a part are pieces of every union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FreeSums
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NearPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SidePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel

/-!
# Exceptional fibres inside a part of a union

A closed three-manifold is the union of two parts along an incompressible surface.  The exceptional
fibres inside the first part are exceptional fibres of the union.  They are those which fix exactly
one vertex of the tree of the surface, and this vertex is a copy of the first part.

## Main results

* `UniversalPairing.IsVertexModel.eq_of_range_le`: what fixes no edge at a vertex fixes no other
  vertex.
* `UniversalPairing.exists_isInclusion_innerFibres`: the fibres inside a part of a union.
-/

open scoped Manifold
open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup
open Canon.TreeSplitting LowDimensionalTopology.Splitting
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)

noncomputable section

namespace UniversalPairing

/-- The footprint of a fibre class with a member is visible. -/
theorem Footprint.IsFibre.isVisible {P : Type} [Group P] {h : P} {t : Footprint P}
    (ht : t.IsFibre h) : t.IsVisible := by
  obtain ⟨c, M, K⟩ := t
  obtain rfl : c = 0 := ht.1
  exact .inl ⟨h, ht.2⟩

section Model

variable {G Γ E V : Type*} [Group G] [Group Γ] [MulAction G E] [MulAction Γ V] {T : SimpleGraph V}
  {v : V} {f : G →* Γ} {ε : E → V} (h : IsVertexModel T v f ε) (hT : T.IsTree)
  (hadj : PreservesAdj Γ T)
include h hT hadj

/-- A group at a vertex that fixes no edge there fixes no other vertex. -/
theorem IsVertexModel.eq_of_range_le {Q : Type*} [Group Q] {θ : Q →* G}
    (hθ : ∀ e : E, ¬ θ.range ≤ stabilizer G e) {u : V} (hu : ∀ k, f (θ k) • u = u) : u = v := by
  by_contra hne
  obtain ⟨x, hx, hx'⟩ := exists_adj_between hT (Ne.symm hne)
  obtain ⟨e, rfl⟩ := h.adj_iff.1 hx
  refine hθ e ?_
  rintro _ ⟨k, rfl⟩
  exact h.map_mem_stabilizer.1 (smul_eq_of_between hT hadj (h.smul_eq _) (hu k) hx')

/-- What carries elements of a vertex group to a group that fixes no edge belongs to the vertex
group. -/
theorem IsVertexModel.exists_map_eq_of_conj {Q : Type*} [Group Q] {θ : Q →* G}
    (hθ : ∀ e : E, ¬ θ.range ≤ stabilizer G e) {k : Γ} {l : Q → G}
    (hk : ∀ n, k * f (l n) * k⁻¹ = f (θ n)) : ∃ k₀, f k₀ = k :=
  h.range_eq.ge (h.eq_of_range_le hT hadj hθ fun n => by
    rw [← hk, smul_smul, inv_mul_cancel_right, mul_smul, h.smul_eq])

/-- **The exceptional fibres of a vertex group** that fix no edge are exceptional fibres. -/
theorem IsVertexModel.isExceptionalMarking_comp_iff {θ : Multiplicative ℤ →* G}
    (hθ : ∀ e : E, ¬ θ.range ≤ stabilizer G e) {C : Set (PowerClass Γ)} :
    IsExceptionalMarking C (f.comp θ) ↔ IsExceptionalMarking (PowerClass.map f ⁻¹' C) θ := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, (range_le_centralizer θ).antisymm' fun k hk => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨h1, (range_le_centralizer _).antisymm' fun k hk => ?_⟩⟩ <;>
    rw [Subgroup.mem_centralizer_singleton_iff] at hk
  · obtain ⟨n, hn⟩ := h2.le (x := f k) (Subgroup.mem_centralizer_singleton_iff.2
      ((map_mul f _ _).symm.trans ((congrArg f hk).trans (map_mul f _ _))))
    exact ⟨n, h.injective hn⟩
  · have hkv : k • v = v := h.eq_of_range_le hT hadj hθ fun n => by
      have h3 : Commute k (f (θ n)) := by
        obtain ⟨i, hi⟩ := mem_zpowers_of_mem_range (θ := f.comp θ) ⟨n, rfl⟩
        exact hi ▸ (show Commute k _ from hk).zpow_right i
      rw [smul_smul, ← h3.eq, mul_smul, h.smul_eq]
    obtain ⟨k, rfl⟩ := h.range_eq.ge hkv
    obtain ⟨n, rfl⟩ := h2.le (x := k) (Subgroup.mem_centralizer_singleton_iff.2 (h.injective (by
      rw [map_mul, map_mul]
      exact hk)))
    exact ⟨n, rfl⟩

end Model

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
  [∀ x, ConnectedSpace (A x).carrier] {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)} {hglue} {x y : Bool}
  {a' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b' : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier} [ConnectedSpace X.carrier]

/-- **The exceptional fibres inside a part** are pieces of every union, namely those which belong to
this part alone. -/
theorem exists_isInclusion_innerFibres (h : (A x).IsUnionAlong (A y) a' b' X i j)
    (hT : ∀ x₀, IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀))
    (c : X.carrier) :
    ∃ inc, (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
        (outer := outer) hglue).IsInclusion exceptionalFibres
          (innerFibres g hA hinj hfin s t outer x) (isPart_left h) inc ∧
      (range fun p => exceptionalFibres.spacePiece (inc p)) =
        {z | exceptionalFibres.IsOwn (range i) (range j) c z} := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A x).carrier
  have : PathConnectedSpace (A x).carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let f := FundamentalGroup.map (unionLeft h) (a x)
  have hf : Injective f := hA.injective_map (isPart_left h) _
  have hm := fun {x₀ : X.carrier} (γ : Path x₀ (unionLeft h (a x))) =>
    isVertexModel_left h (hinj x) (hinj y) γ
  have hm₀ : IsVertexModel (seamGraph (range i) (range j) (unionLeft h (a x)))
      (.inl (Piece.of (mem_range_self (f := i) (a x)) (qmk (.refl _)))) f
      (edgeLeft h (.refl _)) := by
    have e : peripheral (unionLeft h) (Path.refl (unionLeft h (a x))) = f := by
      rw [peripheral, mulEquivOfPath_refl]
      rfl
    exact e ▸ hm (.refl _)
  have hT₀ := hT (unionLeft h (a x))
  have hE := isFibreKind_exceptionalFibres
  have hfib : ∀ {w : sideMarks a x} {k}, (sideMark hA (isPart_left h) w).IsFibre (f k) ↔
      w.1.IsFibre k := by
    intro w k
    rw [← Mark.isFibre_footprint, footprint_sideMark]
  let inc (b : (innerFibres g hA hinj hfin s t outer x).Pt) :
      exceptionalFibres.Pt (FundamentalGroup X.carrier (unionLeft h (a x))) :=
    ⟨(f.comp b.1.1, fun o => sideMark hA (isPart_left h) (b.1.2 o)),
      (hm₀.isExceptionalMarking_comp_iff hT₀.isTree hT₀.adj_smul b.2.1.2).2
        ⟨(hfib.2 b.2.2.1).choose, b.2.1.1.centralizer_eq⟩, hfib.2 b.2.2.1, hfib.2 b.2.2.2⟩
  let _ : MulAction (FundamentalGroup (A x).carrier (a x))
    (innerFibres g hA hinj hfin s t outer x).Pt := (innerFibres g hA hinj hfin s t outer x).action
  have hconj : ∀ (k : FundamentalGroup (A x).carrier (a x)) p,
      exceptionalFibres.map (MulAut.conj (f k)) (inc p) = inc (k • p) :=
    fun k p => hE.ext fun n => (exceptionalFibres.val_map n _ _).trans (by
      let θ : Multiplicative ℤ →* FundamentalGroup (A x).carrier (a x) := p.1.1
      change f k * f (θ n) * (f k)⁻¹ = f (k * θ n * k⁻¹)
      rw [map_mul, map_mul, map_inv])
  refine ⟨inc, ⟨fun _ _ => rfl, fun _ _ => rfl, hconj,
    @fun (k : FundamentalGroup X.carrier (unionLeft h (a x))) p q e => ?_⟩, Subset.antisymm ?_ ?_⟩
  · have hk : ∀ n, k * f (p.1.1 n) * k⁻¹ = f (q.1.1 n) := fun n =>
      (exceptionalFibres.val_map n _ _).symm.trans (congrArg (exceptionalFibres.val n) e)
    obtain ⟨k, rfl⟩ := hm₀.exists_map_eq_of_conj hT₀.isTree hT₀.adj_smul q.2.1.2 hk
    have e' : inc (k • p) = inc q := (hconj k p).symm.trans e
    refine ⟨k, Subtype.ext (Prod.ext (MonoidHom.ext fun n => hf ?_) (funext fun o => ?_))⟩
    · exact congrArg (exceptionalFibres.val n) e'
    · refine Subtype.ext ((footprint_sideMark hA (isPart_left h) _).symm.trans
        (Eq.trans ?_ (footprint_sideMark hA (isPart_left h) _)))
      exact congrArg (fun z => Mark.footprint f (exceptionalFibres.op o z)) e'
  · rintro _ ⟨b, rfl⟩
    let γ : Path c (unionLeft h (a x)) := PathConnectedSpace.somePath _ _
    obtain ⟨p, hp⟩ := (exceptionalFibres.equiv (fundamentalGroupMulEquivOfPath γ)).surjective
      (inc b)
    have hval : ∀ n, exceptionalFibres.val n p = peripheral (unionLeft h) γ (b.1.1 n) := fun n => by
      change _ = (fundamentalGroupMulEquivOfPath γ).symm (f (b.1.1 n))
      rw [MulEquiv.eq_symm_apply]
      exact (exceptionalFibres.val_map n _ p).symm.trans (congrArg (exceptionalFibres.val n) hp)
    refine ⟨p, Quotient.sound ⟨γ, hp⟩, Piece.of (mem_range_self (f := i) (a x)) (qmk γ),
      fun u => ⟨fun hu => ?_, ?_⟩⟩
    · exact (hm γ).eq_of_range_le (hT c).isTree (hT c).adj_smul b.2.1.2 fun n => hval n ▸ hu n
    · rintro rfl n
      exact hval n ▸ (hm γ).smul_eq _
  · rintro _ ⟨p, rfl, v, hv⟩
    obtain ⟨γ, rfl⟩ := exists_of_range (f := unionLeft h) (a x) v
    induction γ using Path.Homotopic.Quotient.ind with
    | mk γ =>
    obtain ⟨ζ, hζ⟩ := exists_comp_eq_of_range_le (hm γ).injective (θ := p.1.1) (by
      rintro _ ⟨n, rfl⟩
      exact (hm γ).range_eq.ge ((hv _).2 rfl n))
    have hval : ∀ n, exceptionalFibres.val n p = peripheral (unionLeft h) γ (ζ n) := fun n =>
      (DFunLike.congr_fun hζ n).symm
    have hζ' : AvoidsBoundary ζ := fun e he => Sum.inr_ne_inl ((hv (edgeLeft h γ e)).1 fun n =>
      hval n ▸ (hm γ).map_mem_stabilizer.2 (he ⟨n, rfl⟩))
    let p' := exceptionalFibres.map (fundamentalGroupMulEquivOfPath γ) p
    have e : p'.1.1 = f.comp ζ := MonoidHom.ext fun n => (exceptionalFibres.val_map n _ p).trans
      ((MulEquiv.eq_symm_apply _).1 (hval n))
    obtain ⟨h1, h2, h3⟩ := p'.2
    rw [e] at h1 h2 h3
    let t o : sideMarks a x := ⟨(p'.1.2 o).footprint f, by
      cases o
      exacts [((Mark.isFibre_footprint (f := f)).2 h2).isVisible,
        ((Mark.isFibre_footprint (f := f)).2 h3).isVisible],
      X, unionLeft h, isPart_left h, p'.1.2 o, rfl⟩
    refine ⟨⟨(ζ, t), ⟨⟨trivial, ((hm₀.isExceptionalMarking_comp_iff hT₀.isTree hT₀.adj_smul
      hζ').1 h1).centralizer_eq⟩, hζ'⟩, Mark.isFibre_footprint.2 h2,
        Mark.isFibre_footprint.2 h3⟩, ?_⟩
    refine Eq.trans (congrArg exceptionalFibres.spacePiece (a₂ := p') ?_) (Quotient.sound ⟨γ, rfl⟩ :
      exceptionalFibres.spacePiece p = exceptionalFibres.spacePiece p').symm
    exact hE.ext fun n => (DFunLike.congr_fun e n).symm

end UniversalPairing
