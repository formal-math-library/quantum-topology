/-
Classes of coverings that come from a piece of a 4-manifold.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.Solvable.DerivedCovering
import Canon.Lemmas.Knot.Solvable.DualClasses
import Canon.Lemmas.Knot.Solvable.LiftedNumber
import Canon.Lemmas.Knot.Solvable.WallNumber
import Canon.Lemmas.FurtherNotions.LocalPreservation.Covering
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Classes of a piece

Let `f : V → W` be a map of compact 4-manifolds that embeds the interior as an open subset.  The
coverings of `V` map to the coverings of `W` to which they lift, and these maps carry the classes.
Classes that come from disjoint pieces have the intersection number zero.  Dual classes of `V` keep
their intersection numbers.

## Main results

* `TopManifold.IsPieceClass.isIntersectionNumber_zero`: classes of disjoint pieces.
* `Supplements.HasDualClasses.exists_piece`: the dual classes of a piece.
-/

open Supplements
open AlgebraicTopology CategoryTheory Set SingularHomology MixedLemmas MixedLemmas.HalfSolvable
open Topology

noncomputable section

namespace TopManifold

/-- The loops of a covering, for the other order of the product. -/
theorem range_map_eq_derivedSeries {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : C(E, X)} {e : E} {n : ℕ}
    (h : (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ n) :
    (FundamentalGroup.map p e).range = derivedSeries (FundamentalGroup X (p e)) n := by
  have hm : ∀ γ, FundamentalGroup.mapOfEq p (rfl : p e = p e) γ = FundamentalGroup.map p e γ :=
    fun γ => (FundamentalGroup.mapOfEq_apply p rfl γ).trans (by simp)
  ext g
  rw [← FurtherNotions.Wall.op_mem_derivedSeries_iff, ← h]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨MulOpposite.op γ, congrArg MulOpposite.op (hm γ)⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ.unop, (hm _).symm.trans (MulOpposite.op_injective hγ)⟩

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

/-- The class `x` of the covering `π : E → W` **comes from the piece** `f : V → W`: it comes from a
covering of `V`. -/
def IsPieceClass {E : Type} [TopologicalSpace E] (f : C(V, W)) (π : C(E, W)) (x : integralH2 E) :
    Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : PathConnectedSpace D) (p : C(D, V)) (F : C(D, E)),
    IsCoveringMap p ∧ π.comp F = f.comp p ∧ x ∈ LinearMap.range (integralH2Map F)

/-- Maps induced by composites. -/
theorem integralH2Map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : integralH2 X) :
    integralH2Map (g.comp f) x = integralH2Map g (integralH2Map f x) := by
  rw [integralH2Map, TopCat.ofHom_comp, Functor.map_comp]
  rfl

/-- The covering transformations keep the classes of a piece. -/
theorem IsPieceClass.deck {E : Type} [TopologicalSpace E] {f : C(V, W)} {π : C(E, W)}
    {x : integralH2 E} (h : IsPieceClass f π x) (τ : deckTransformations π) :
    IsPieceClass f π (integralH2Map (τ.1 : C(E, E)) x) := by
  obtain ⟨D, _, _, p, F, hp, hF, x, rfl⟩ := h
  exact ⟨D, _, ‹_›, p, (τ.1 : C(E, E)).comp F, hp, ContinuousMap.ext fun c =>
    (congrFun τ.2 (F c)).trans (DFunLike.congr_fun hF c), x, integralH2Map_comp _ _ _⟩

/-- The classes of a piece go to such classes of a lower covering. -/
theorem IsPieceClass.push {E' E : Type} [TopologicalSpace E'] [TopologicalSpace E] {f : C(V, W)}
    {r : C(E', E)} {q : C(E, W)} {x : integralH2 E'} (h : IsPieceClass f (q.comp r) x) :
    IsPieceClass f q (integralH2Map r x) := by
  obtain ⟨D, _, _, p, F, hp, hF, x, rfl⟩ := h
  exact ⟨D, _, ‹_›, p, r.comp F, hp, hF, x, integralH2Map_comp _ _ _⟩

/-- **Classes of disjoint pieces** have the intersection number zero. -/
theorem IsPieceClass.isIntersectionNumber_zero {V' E : Type} [TopologicalSpace V']
    [TopologicalSpace E] [CompactSpace V] [CompactSpace V'] [CompactSpace W] [PreconnectedSpace E]
    (hV : IsTopologicalManifold (2 + 2) V) (hV' : IsTopologicalManifold (2 + 2) V')
    (hW : IsTopologicalManifold (2 + 2) W) {f : C(V, W)} {f' : C(V', W)}
    (hf : IsOpenEmbedding ((manifoldInterior (2 + 2) V).domRestrict f))
    (hf' : IsOpenEmbedding ((manifoldInterior (2 + 2) V').domRestrict f'))
    (hd : Disjoint (f '' manifoldInterior (2 + 2) V) (f' '' manifoldInterior (2 + 2) V'))
    {π : C(E, W)} (hπ : IsCoveringMap π) (o : Orientation (2 + 2) E) {x y : integralH2 E}
    (hx : IsPieceClass f π x) (hy : IsPieceClass f' π y) : IsIntersectionNumber o x y 0 := by
  obtain ⟨D, _, _, p, F, hp, hF, x, rfl⟩ := hx
  obtain ⟨D', _, _, p', F', hp', hF', y, rfl⟩ := hy
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have hE := isTopologicalManifold_of_isCoveringMap hW hπ
  have hD := isTopologicalManifold_of_isCoveringMap hV hp
  have hD' := isTopologicalManifold_of_isCoveringMap hV' hp'
  obtain ⟨φ, hφ, hφF⟩ := exists_isLocalHomeomorph_manifoldInterior hD hV hE hp.isLocalHomeomorph
    hπ.isLocalHomeomorph hf hF
  obtain ⟨φ', -, hφF'⟩ := exists_isLocalHomeomorph_manifoldInterior hD' hV' hE hp'.isLocalHomeomorph
    hπ.isLocalHomeomorph hf' hF'
  obtain ⟨x, rfl⟩ := (bijective_homologyMap_manifoldInterior hD 2).2 x
  obtain ⟨y, rfl⟩ := (bijective_homologyMap_manifoldInterior hD' 2).2 y
  have h := isIntersectionNumber_zero_of_disjoint hE o (g := φ) (h := φ') hφ.isOpenMap.isOpen_range
    (disjoint_left.2 ?_) x y
  · rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(_, E)).comp φ =
      F.comp ⟨Subtype.val, continuous_subtype_val⟩ from ContinuousMap.ext hφF,
      show (⟨Subtype.val, continuous_subtype_val⟩ : C(_, E)).comp φ' =
      F'.comp ⟨Subtype.val, continuous_subtype_val⟩ from ContinuousMap.ext hφF',
      integralH2Map_comp, integralH2Map_comp] at h
    exact h
  · rintro _ ⟨c, rfl⟩ ⟨c', hc⟩
    refine disjoint_left.1 hd ⟨p c, (Set.ext_iff.1 (manifoldInterior_eq_preimage
      hp.isLocalHomeomorph) c.1).1 c.2, rfl⟩ ⟨p' c', (Set.ext_iff.1 (manifoldInterior_eq_preimage
      hp'.isLocalHomeomorph) c'.1).1 c'.2, ?_⟩
    refine (DFunLike.congr_fun hF' c'.1).symm.trans (Eq.trans ?_ (DFunLike.congr_fun hF c.1))
    exact congrArg π ((hφF' c').symm.trans ((congrArg Subtype.val hc).trans (hφF c)))

open scoped Classical in
/-- **The dual classes of a piece**, in coverings of the whole manifold to which the
coverings of the piece lift. -/
theorem _root_.Supplements.HasDualClasses.exists_piece [CompactSpace V] [CompactSpace W]
    (hV : IsTopologicalManifold (2 + 2) V) (hW : IsTopologicalManifold (2 + 2) W) {f : C(V, W)}
    (hf : IsOpenEmbedding ((manifoldInterior (2 + 2) V).domRestrict f)) {a b a' b' : ℕ}
    (ha : ∀ v, (derivedSeries (FundamentalGroup V v) a).map (FundamentalGroup.map f v) ≤
      derivedSeries (FundamentalGroup W (f v)) a')
    (hb : ∀ v, (derivedSeries (FundamentalGroup V v) b).map (FundamentalGroup.map f v) ≤
      derivedSeries (FundamentalGroup W (f v)) b')
    {E' E : Type} [TopologicalSpace E'] [TopologicalSpace E]
    [PathConnectedSpace E'] [PathConnectedSpace E] {r : C(E', E)} {q : C(E, W)}
    (hqr : IsNormalCovering (q.comp r)) (hs : Function.Surjective (q.comp r))
    (hq : IsNormalCovering q)
    (hliftr : ∀ (T : Type) [TopologicalSpace T] [PathConnectedSpace T]
      [LocallyPathConnectedSpace T] (g : C(T, W)) (s : T) (e : E'), q.comp r e = g s →
        (FundamentalGroup.map g s).range ≤ derivedSeries (FundamentalGroup W (g s)) a' →
          ∃ F : C(T, E'), F s = e ∧ (q.comp r).comp F = g)
    (hlift : ∀ (T : Type) [TopologicalSpace T] [PathConnectedSpace T]
      [LocallyPathConnectedSpace T] (g : C(T, W)) (s : T) (e : E), q e = g s →
        (FundamentalGroup.map g s).range ≤ derivedSeries (FundamentalGroup W (g s)) b' →
          ∃ F : C(T, E), F s = e ∧ q.comp F = g)
    (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E)
    (h : HasDualClasses a b V) :
    ∃ (k : ℕ) (l : Fin k → integralH2 E') (d : Fin k → integralH2 E),
      (∀ i j (τ : deckTransformations (q.comp r)),
        IsIntersectionNumber o' (l i) (integralH2Map (τ.1 : C(E', E')) (l j)) 0) ∧
      (∀ i j (τ : deckTransformations q), IsIntersectionNumber o (integralH2Map r (l i))
        (integralH2Map (τ.1 : C(E, E)) (d j)) (if i = j ∧ τ = 1 then 1 else 0)) ∧
      (∀ i, IsPieceClass f (q.comp r) (l i)) ∧ (∀ i, IsPieceClass f q (d i)) ∧
      Module.rank ℤ (integralH2 V) = 2 * k := by
  obtain ⟨D', D, _, _, s, p, e, oD', oD, k, l, d, hll, hld, hrank⟩ := h
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, hrank⟩
  obtain ⟨hps, -, _, -, hNs, -⟩ := hll ⟨0, hk⟩ ⟨0, hk⟩
  obtain ⟨hp, -, _, -, hN, -⟩ := hld ⟨0, hk⟩ ⟨0, hk⟩
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := (isTopologicalManifold_of_isCoveringMap hV
    hps.isCoveringMap).locallyPathConnectedSpace
  have := (isTopologicalManifold_of_isCoveringMap hV hp.isCoveringMap).locallyPathConnectedSpace
  have hrange : ∀ {C : Type} [TopologicalSpace C] {c : C} {g : C(C, V)} {m n : ℕ},
      (∀ v, (derivedSeries (FundamentalGroup V v) n).map (FundamentalGroup.map f v) ≤
        derivedSeries (FundamentalGroup W (f v)) m) →
      (FundamentalGroup.Concat.map g (rfl : g c = g c)).range = derivedSeries _ n →
      (FundamentalGroup.map (f.comp g) c).range ≤
        derivedSeries (FundamentalGroup W (f.comp g c)) m := fun {C _ c g m n} hmn h => by
    rintro _ ⟨γ, rfl⟩
    exact hmn (g c) ⟨FundamentalGroup.map g c γ, (range_map_eq_derivedSeries h).le ⟨γ, rfl⟩,
      (FundamentalGroup.map_comp_apply _ _ _ _).symm⟩
  obtain ⟨e', he'⟩ := hs (f.comp (p.comp s) e)
  obtain ⟨F', -, hF'⟩ := hliftr D' (f.comp (p.comp s)) e e' he' (hrange ha hNs)
  obtain ⟨F, hFe, hF⟩ := hlift D (f.comp p) (s e) (r (F' e)) (DFunLike.congr_fun hF' e)
    (hrange hb hN)
  have hrF : r.comp F' = F.comp s := eq_of_lifts (p := p.comp s) (f := f) hq.isCoveringMap
    (by rw [← ContinuousMap.comp_assoc, hF']) (by rw [← ContinuousMap.comp_assoc, hF,
      ContinuousMap.comp_assoc]) (e := e) hFe.symm
  obtain ⟨u', hu'⟩ := exists_isIntersectionNumber_lift hV hW hps hqr.isCoveringMap hf hF' oD' o'
  obtain ⟨u, hu⟩ := exists_isIntersectionNumber_lift hV hW hp hq.isCoveringMap hf hF oD o
  have hsm : ∀ {x y : integralH2 E} {m : ℤ}, IsIntersectionNumber o x y m →
      IsIntersectionNumber o x ((u : ℤ) • y) (u * m) := fun {x y m} h => by
    obtain ⟨x', y', K, μ, α, hx, rfl, hK, hμ, hμo, hcap, rfl⟩ := h
    exact ⟨x', (u : ℤ) • y', K, μ, α, hx, map_zsmul _ _ _, hK, hμ, hμo, hcap, by
      rw [map_zsmul, smul_eq_mul]⟩
  refine ⟨k, fun i => integralH2Map F' (l i), fun j => (u : ℤ) • integralH2Map F (d j),
    fun i j τ => ?_, fun i j τ => ?_, fun i => ⟨D', _, ‹_›, p.comp s, F', hps.isCoveringMap, hF',
      l i, rfl⟩, fun i => ⟨D, _, ‹_›, p, F, hp.isCoveringMap, hF, (u : ℤ) • d i, map_zsmul _ _ _⟩,
    hrank⟩
  · have h0 := hu' ((τ.1 : C(E', E')).comp F') (ContinuousMap.ext fun c =>
      (congrFun τ.2 (F' c)).trans (DFunLike.congr_fun hF' c)) (l i) (l j) (fun _ => 0) fun σ => by
        have h := FurtherNotions.Wall.IsIntersectionNumber.deck (P := False)
          (by rw [if_neg not_false]; exact hll i j) σ
        rwa [if_neg fun h => h.1] at h
    rw [integralH2Map_comp] at h0
    simpa using h0
  · have h1 := hsm (hu ((τ.1 : C(E, E)).comp F) (ContinuousMap.ext fun c =>
      (congrFun τ.2 (F c)).trans (DFunLike.congr_fun hF c)) (integralH2Map s (l i)) (d j) _
        fun σ => FurtherNotions.Wall.IsIntersectionNumber.deck (hld i j) σ)
    have hτ : F = (τ.1 : C(E, E)).comp F ↔ τ = 1 := ⟨fun h => Subtype.ext (Homeomorph.ext (congrFun
      (hq.isCoveringMap.eq_of_comp_eq τ.1.continuous continuous_id τ.2 (F (s e))
        (DFunLike.congr_fun h (s e)).symm))), fun h => h ▸ rfl⟩
    rw [finsum_eq_single _ 1 fun σ hσ => by simp [hσ], ← mul_assoc, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul, integralH2Map_comp, ← integralH2Map_comp F s,
      ← hrF, integralH2Map_comp r F'] at h1
    rw [map_zsmul]
    convert h1 using 1
    rw [finsum_eq_if]
    refine Eq.trans ?_ (if_congr hτ.symm rfl rfl)
    by_cases h : i = j <;> simp [h]

end TopManifold
