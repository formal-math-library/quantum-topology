import Canon.Lemmas.Links3.Knot.NeighbourhoodOrientation
import Canon.Lemmas.Links3.Proofs.Knot.SummandFilling
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model

/-!
# Models and splittings of composite knot exteriors

`Canon.CompositeExterior.Model` cuts the exterior of a tube into copies of other exteriors and a
planar pattern times the circle of meridians.  It also has a circle valued map that extends the
meridian angle, and maps which collapse everything but one of the copies.  The official
`Published3.CompositeSplitting` has the pieces only, the disc with round holes as pattern, and fixed
coordinates of the boundary tori.

The exterior of a knot has a model with given copies exactly when it has an official splitting whose
summands have these exteriors and are framed such that the meridian angle extends to them.  Every
pattern is a disc with round holes, and in the coordinates given by the product the copies are
exteriors of knots again.  Conversely the other maps of the model are glued from the pieces; they
turn round one hole of the disc and are constant on the circles of the others.

## Main results

* `Published3.Links.CompositeExterior.nonempty_model_iff`: models and splittings.
* `Published3.Links.CompositeExterior.exists_nonempty_model_iff`: tubes and official neighbourhoods.
-/

open Metric Set Topology Function

noncomputable section

namespace Published3.Links.CompositeExterior

open Canon (SolidTorus SphereThree IsTube knotExterior tubeCore knotExteriorToCompl Torus)
open Canon.CompositeExterior (PlanarPattern Model)
open Knot (IsOrientedNeighbourhood neighbourhoodExterior)

/-- Maps of embedded pieces which agree where the pieces meet can be glued. -/
theorem exists_glue {X Z W ι : Type*} {Y : ι → Type*} [Finite ι] [TopologicalSpace X]
    [TopologicalSpace Z] [TopologicalSpace W] [∀ i, TopologicalSpace (Y i)] [CompactSpace X]
    [∀ i, CompactSpace (Y i)] [T2Space Z] {f : C(X, Z)} {g : ∀ i, C(Y i, Z)} (hf : Injective f)
    (hg : ∀ i, Injective (g i)) (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hu : range f ∪ ⋃ i, range (g i) = univ) (a : C(X, W)) (b : ∀ i, C(Y i, W))
    (hab : ∀ i x y, f x = g i y → a x = b i y) :
    ∃ F : C(Z, W), (∀ x, F (f x) = a x) ∧ ∀ i y, F (g i y) = b i y := by
  let p : C(X ⊕ Σ i, Y i, Z) := ⟨Sum.elim f fun y => g y.1 y.2,
    continuous_sumElim.2 ⟨f.continuous, continuous_sigma fun i => (g i).continuous⟩⟩
  let q : C(X ⊕ Σ i, Y i, W) := ⟨Sum.elim a fun y => b y.1 y.2,
    continuous_sumElim.2 ⟨a.continuous, continuous_sigma fun i => (b i).continuous⟩⟩
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous fun z => by
    rcases hu.ge (mem_univ z) with ⟨x, hx⟩ | hz
    · exact ⟨.inl x, hx⟩
    · obtain ⟨i, y, hy⟩ := mem_iUnion.1 hz
      exact ⟨.inr ⟨i, y⟩, hy⟩
  have hq : FactorsThrough q p := by
    rintro (x | ⟨i, x⟩) (y | ⟨j, y⟩) h
    · exact congrArg a (hf h)
    · exact hab j x y h
    · exact (hab i y x h.symm).symm
    · obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) ⟨x, rfl⟩ ⟨y, h.symm⟩
      exact congrArg (b i) (hg i h)
  exact ⟨hp.lift q hq, fun x => DFunLike.congr_fun (hp.lift_comp q hq) (.inl x),
    fun i y => DFunLike.congr_fun (hp.lift_comp q hq) (.inr ⟨i, y⟩)⟩

variable {X : Type*} [TopologicalSpace X]

/-- The closed tube of a neighbourhood. -/
def tube (ν : Circle × ℂ → X) (p : SolidTorus) : X := ν (p.1, p.2)

/-- The closed tube of a neighbourhood is a tube. -/
theorem isTube_tube {ν : Circle × ℂ → X} (h : IsOpenEmbedding ν) : IsTube (tube ν) :=
  ⟨ν, h, fun _ => rfl⟩

omit [TopologicalSpace X] in
/-- The two exteriors are the same set. -/
theorem exterior_tube (ν : Circle × ℂ → X) : neighbourhoodExterior ν = knotExterior (tube ν) := by
  rw [neighbourhoodExterior, knotExterior, Canon.tubeExterior, iUnion_const]
  congr 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2), hp, rfl⟩

/-- The exterior left by a neighbourhood is the exterior of its closed tube. -/
def exteriorHomeomorph (ν : Circle × ℂ → X) : neighbourhoodExterior ν ≃ₜ knotExterior (tube ν) :=
  .setCongr (exterior_tube ν)

/-- The planar parts agree. -/
def planeHomeomorph (n : ℕ) : (standardPattern n).domain ≃ₜ discWithHoles n :=
  .setCongr (domain_standardPattern n)

variable {k : Circle → SphereThree} {ν : Circle × ℂ → SphereThree} {n : ℕ}
  {K : Fin n → Circle → SphereThree} {μ : Fin n → Circle × ℂ → SphereThree}

/-- The exterior is compact. -/
theorem compactSpace_exterior (h : IsOrientedNeighbourhood k ν) :
    CompactSpace (neighbourhoodExterior ν) :=
  have := (isTube_tube h.isOpenEmbedding).compactSpace_knotExterior
  (exteriorHomeomorph ν).symm.compactSpace

/-- A homeomorphism of the sphere carries exteriors to exteriors. -/
theorem mem_exterior_comp (ρ : SphereThree ≃ₜ SphereThree) (x : SphereThree) :
    x ∈ neighbourhoodExterior ν ↔ ρ x ∈ neighbourhoodExterior (ρ ∘ ν) := by
  rw [neighbourhoodExterior, neighbourhoodExterior, image_comp, ← image_compl_eq ρ.bijective,
    ρ.injective.mem_set_image]

/-- An embedded solid torus is an official neighbourhood, up to a reflection of the sphere. -/
theorem exists_isOrientedNeighbourhood (hν : IsOpenEmbedding ν) :
    ∃ ρ : SphereThree ≃ₜ SphereThree, IsOrientedNeighbourhood (fun z => ρ (ν (z, 0))) (ρ ∘ ν) :=
  (Knot.isOrientedNeighbourhood_or hν).elim (fun h => ⟨.refl _, h⟩) fun h => ⟨_, h⟩

/-- **The knot of a piece.**  A piece of the exterior of a neighbourhood that meets a disc with
holes times a circle in the torus over one of the holes is the exterior of an official neighbourhood
with the same coordinates. -/
theorem exists_summand (hν : IsOpenEmbedding ν) {σ : SolidTorus → SphereThree} (hσ : IsTube σ)
    {i : Fin n} {P : C(discWithHoles n × Circle, neighbourhoodExterior ν)} (hPi : Injective P)
    (hPo : ∀ (p : discWithHoles n) (z w : Circle), (p : ℂ) = z →
      (P (p, w) : SphereThree) = ν (z, w))
    {Q : C(knotExterior σ, neighbourhoodExterior ν)} (hQi : Injective Q) (q : Torus ≃ₜ Torus)
    (hPQ : ∀ p w x, P (p, w) = Q x ↔
      ∃ z : Circle, n * (p : ℂ) = (i : ℕ) + z / 4 ∧ hσ.exteriorTorusMap (q (z, w)) = x) :
    ∃ (k : Circle → SphereThree) (μ : Circle × ℂ → SphereThree) (h : IsOrientedNeighbourhood k μ)
      (e : knotExterior σ ≃ₜ neighbourhoodExterior μ),
      ∀ p, e (hσ.exteriorTorusMap (q p)) = h.boundaryPoint p := by
  obtain ⟨f, hf, hσf⟩ := id hσ
  obtain rfl : σ = tube f := funext hσf
  have := hσ.compactSpace_knotExterior
  let c := exteriorHomeomorph f
  obtain ⟨μ, hμ, hμQ, hμq⟩ := exists_neighbourhood q hν hf (P := fun x => P x) (by fun_prop)
    (Subtype.val_injective.comp hPi) (fun x => (P x).2) hPo (Q := fun x => Q (c x)) (by fun_prop)
    (Subtype.val_injective.comp (hQi.comp c.injective)) (fun x => (Q (c x)).2) fun p w x =>
      Subtype.ext_iff.symm.trans ((hPQ p w (c x)).trans (exists_congr fun z =>
        and_congr_right fun _ => Subtype.ext_iff))
  obtain ⟨ρ, hρ⟩ := exists_isOrientedNeighbourhood hμ
  have hQe : IsEmbedding fun x : neighbourhoodExterior f => (Q (c x) : SphereThree) :=
    IsEmbedding.subtypeVal.comp ((Q.continuous.isClosedEmbedding hQi).isEmbedding.comp
      c.isEmbedding)
  refine ⟨_, _, hρ, c.symm.trans ((hQe.toHomeomorph.trans (.setCongr hμQ.symm)).trans
    (ρ.subtype (mem_exterior_comp ρ))), fun p => Subtype.ext (congrArg ρ ?_)⟩
  exact hμq p.1 p.2 _ rfl

/-- A model gives a splitting and meridian angles of the summands. -/
theorem exists_splitting (h : IsOrientedNeighbourhood k ν) {σ : Fin n → SolidTorus → SphereThree}
    {hσ : ∀ i, IsTube (σ i)} (𝔐 : Model (isTube_tube h.isOpenEmbedding) σ hσ) :
    ∃ (K : Fin n → Circle → SphereThree) (μ : Fin n → Circle × ℂ → SphereThree)
      (hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)), Nonempty (CompositeSplitting h hμ) ∧
        ∀ i, Nonempty (knotExterior (σ i) ≃ₜ neighbourhoodExterior (μ i)) ∧
          ∃ ψ : C(neighbourhoodExterior (μ i), Circle), ∀ p, ψ ((hμ i).boundaryPoint p) = p.2 := by
  obtain ⟨H, s, hH, hHi⟩ := exists_homeomorph_domain 𝔐.pattern
  let c := exteriorHomeomorph ν
  let P : C(discWithHoles n × Circle, neighbourhoodExterior ν) :=
    ⟨fun p => c.symm (𝔐.fibre (H.symm p.1, p.2)), by fun_prop⟩
  let Q (i) : C(knotExterior (σ i), neighbourhoodExterior ν) :=
    ⟨fun x => c.symm (𝔐.piece i x), by fun_prop⟩
  have hPi : Injective P := c.symm.injective.comp
    (𝔐.fibre_injective.comp (H.symm.injective.prodMap injective_id))
  have hPo (p : discWithHoles n) (z w : Circle) (hp : (p : ℂ) = z) :
      P (p, w) = h.boundaryPoint (z, w) := by
    obtain rfl : H ⟨z, 𝔐.pattern.coe_mem_domain z⟩ = p := Subtype.ext ((hH z).trans hp.symm)
    change c.symm (𝔐.fibre (H.symm (H _), w)) = _
    rw [H.symm_apply_apply, 𝔐.fibre_coe]
    rfl
  have hQi (i) : Injective (Q i) := c.symm.injective.comp (𝔐.piece_injective i)
  let q (i) := ((signedCircle (s i)).prodCongr (.refl Circle)).trans (𝔐.coord i)
  have hss (i) (z : Circle) : (z ^ (s i : ℤ)) ^ (s i : ℤ) = z :=
    (signedCircle (s i)).symm_apply_apply z
  have hfib (i) (z w : Circle) : 𝔐.fibre (⟨_, 𝔐.pattern.circle_mem_domain i z⟩, w) =
      𝔐.piece i ((hσ i).exteriorTorusMap (q i (z ^ (s i : ℤ), w))) := by
    rw [𝔐.fibre_circle]
    exact congrArg (fun z => 𝔐.piece i ((hσ i).exteriorTorusMap (𝔐.coord i (z, w)))) (hss i z).symm
  have hPQ (i p w x) : P (p, w) = Q i x ↔
      ∃ z : Circle, n * (p : ℂ) = (i : ℕ) + z / 4 ∧ (hσ i).exteriorTorusMap (q i (z, w)) = x := by
    refine (c.symm.injective.eq_iff (a := 𝔐.fibre (H.symm p, w)) (b := 𝔐.piece i x)).trans ?_
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := 𝔐.mem_circle_of_fibre_eq _ i x hx
      obtain rfl : H ⟨_, 𝔐.pattern.circle_mem_domain i z⟩ = p :=
        (congrArg H (Subtype.ext hz)).trans (H.apply_symm_apply p)
      rw [H.symm_apply_apply, hfib] at hx
      exact ⟨_, hHi i z, 𝔐.piece_injective i hx⟩
    · rintro ⟨z, hz, rfl⟩
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (cast_pos i).ne'
      have h1 := hHi i (z ^ (s i : ℤ))
      rw [hss, ← hz, mul_right_inj' hn] at h1
      rw [← Subtype.ext h1, H.symm_apply_apply, hfib, hss]
  choose K μ hμ e he using fun i => exists_summand h.isOpenEmbedding (hσ i) hPi
    (fun p z w hp => congrArg Subtype.val (hPo p z w hp)) (hQi i) (q i) (hPQ i)
  have he' (i p x) : (hσ i).exteriorTorusMap (q i p) = (e i).symm x ↔
      x = (hμ i).boundaryPoint p := by
    rw [Homeomorph.eq_symm_apply, he, eq_comm]
  refine ⟨K, μ, hμ, ⟨{
    product := P
    summand := fun i => (Q i).comp (e i).symm
    product_outer := hPo
    product_eq_iff := fun i p w x => (hPQ i p w _).trans (exists_congr fun z =>
      and_congr_right fun _ => he' i (z, w) x)
    product_injective := hPi
    summand_injective := fun i => (hQi i).comp (e i).symm.injective
    disjoint_summand := fun i j hij => disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
      disjoint_left.1 (𝔐.disjoint_piece hij) ⟨_, rfl⟩ ⟨_, c.symm.injective (hz.trans hy.symm)⟩
    range_union := eq_univ_of_forall fun x => (𝔐.exists_eq (c x)).imp
      (fun ⟨p, hp⟩ => ⟨(H p.1, p.2), ?_⟩) fun ⟨i, y, hy⟩ => mem_iUnion.2 ⟨i, e i y, ?_⟩ }⟩,
    fun i => ⟨⟨e i⟩, ⟨fun x => 𝔐.angle (𝔐.piece i ((e i).symm x)), by fun_prop⟩, fun p => ?_⟩⟩
  · change c.symm (𝔐.fibre (H.symm (H p.1), p.2)) = x
    rw [H.symm_apply_apply, hp, c.symm_apply_apply]
  · change c.symm (𝔐.piece i ((e i).symm (e i y))) = x
    rw [(e i).symm_apply_apply, hy, c.symm_apply_apply]
  · change 𝔐.angle (𝔐.piece i ((e i).symm ((hμ i).boundaryPoint p))) = p.2
    have h1 := hfib i (p.1 ^ (s i : ℤ)) p.2
    rw [hss] at h1
    rw [← (he' i p _).2 rfl, ← h1, 𝔐.angle_fibre]

/-- A splitting, meridian angles of the summands and other coordinates of their exteriors give a
model. -/
theorem nonempty_model {h : IsOrientedNeighbourhood k ν}
    {hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)} (S : CompositeSplitting h hμ)
    (ψ : ∀ i, C(neighbourhoodExterior (μ i), Circle))
    (hψ : ∀ i p, ψ i ((hμ i).boundaryPoint p) = p.2) {σ : Fin n → SolidTorus → SphereThree}
    (hσ : ∀ i, IsTube (σ i)) (e' : ∀ i, neighbourhoodExterior (μ i) ≃ₜ knotExterior (σ i))
    (q : Fin n → Torus ≃ₜ Torus)
    (hq : ∀ i p, e' i ((hμ i).boundaryPoint p) = (hσ i).exteriorTorusMap (q i p)) :
    Nonempty (Model (isTube_tube h.isOpenEmbedding) σ hσ) := by
  have := compactSpace_exterior h
  have := fun i => compactSpace_exterior (hμ i)
  have : CompactSpace (standardPattern n).domain :=
    isCompact_iff_compactSpace.1 (standardPattern n).isCompact_domain
  let c := planeHomeomorph n
  let e := exteriorHomeomorph ν
  let f : C((standardPattern n).domain × Circle, neighbourhoodExterior ν) :=
    S.product.comp ⟨fun p => (c p.1, p.2), by fun_prop⟩
  have hf : Injective f := S.product_injective.comp (c.injective.prodMap injective_id)
  have hu : range f ∪ ⋃ i, range (S.summand i) = univ := by
    rw [← S.range_union]
    congr 1
    exact (c.surjective.prodMap surjective_id).range_comp S.product
  have hfi (i p w x) : f (p, w) = S.summand i x ↔
      ∃ z, (standardPattern n).circle i z = p ∧ x = (hμ i).boundaryPoint (z, w) := by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (cast_pos i).ne'
    refine (S.product_eq_iff i (c p) w x).trans (exists_congr fun z => and_congr_left fun _ => ?_)
    rw [← mul_circle, mul_right_inj' hn]
    exact eq_comm
  obtain ⟨A, hA1, hA2⟩ := exists_glue hf S.summand_injective S.disjoint_summand hu ⟨Prod.snd,
    continuous_snd⟩ ψ fun i p x hp => by
      obtain ⟨z, -, rfl⟩ := (hfi i p.1 p.2 x).1 hp
      exact (hψ i (z, p.2)).symm
  choose g hg1 hg2 hg3 using exists_turning (n := n)
  let T (i) : C(Torus, ↥(tubeCore (σ i))ᶜ) :=
    (knotExteriorToCompl _).comp ((hσ i).exteriorTorusMap.comp (q i : C(Torus, Torus)))
  have hR (i) : ∃ R : C(neighbourhoodExterior ν, ↥(tubeCore (σ i))ᶜ),
      (∀ p, R (f p) = T i (g i p.1, p.2)) ∧
        ∀ x, R (S.summand i x) = knotExteriorToCompl _ (e' i x) := by
    obtain ⟨R, hR1, hR2⟩ := exists_glue hf S.summand_injective S.disjoint_summand hu
      ((T i).comp ⟨fun p => (g i p.1, p.2), by fun_prop⟩)
      (update (fun j => (T i).comp ⟨fun x =>
        (g i ⟨_, (standardPattern n).circle_mem_domain j 1⟩, ψ j x), by fun_prop⟩) i
          ((knotExteriorToCompl _).comp (e' i : C(_, _)))) fun j p x hp => by
        obtain ⟨z, hz, rfl⟩ := (hfi j p.1 p.2 x).1 hp
        have hz' : p.1 = ⟨_, (standardPattern n).circle_mem_domain j z⟩ := Subtype.ext hz.symm
        rcases eq_or_ne j i with rfl | hj
        · rw [update_self]
          change T j (g j p.1, p.2) = knotExteriorToCompl _ (e' j ((hμ j).boundaryPoint (z, p.2)))
          rw [hz', hg2, hq]
          rfl
        · rw [update_of_ne hj]
          change T i (g i p.1, p.2) = T i (_, _)
          rw [hz', hg3 i j hj, hψ]
    exact ⟨R, hR1, fun x => (hR2 i x).trans (by rw [update_self]; rfl)⟩
  choose R hR1 hR2 using hR
  have hfo (z w : Circle) :
      f (⟨z, (standardPattern n).coe_mem_domain z⟩, w) = h.boundaryPoint (z, w) :=
    S.product_outer _ z w rfl
  let F : C(_, knotExterior (tube ν)) := ⟨e ∘ f, e.continuous.comp f.continuous⟩
  let G (i) : C(knotExterior (σ i), knotExterior (tube ν)) :=
    ⟨e ∘ S.summand i ∘ (e' i).symm, by fun_prop⟩
  have hG (i) : range (G i) = e '' range (S.summand i) := by
    change range (e ∘ S.summand i ∘ (e' i).symm) = _
    rw [range_comp, (e' i).symm.surjective.range_comp]
  refine ⟨{
    pattern := standardPattern n
    fibre := F
    fibre_injective := e.injective.comp hf
    fibre_coe := fun z w => congrArg e (hfo z w)
    piece := G
    piece_injective := fun i =>
      e.injective.comp ((S.summand_injective i).comp (e' i).symm.injective)
    disjoint_piece := fun i j hij => by
      change Disjoint (range (G i)) (range (G j))
      rw [hG, hG]
      exact (disjoint_image_iff e.injective).2 (S.disjoint_summand hij)
    coord := q
    fibre_circle := fun i z w => congrArg e ((hfi i _ w _).2 ⟨z, rfl, by
      rw [← hq]
      exact (e' i).symm_apply_apply _⟩)
    mem_circle_of_fibre_eq := fun p i x hx => by
      obtain ⟨z, hz, -⟩ := (hfi i p.1 p.2 _).1 (e.injective hx)
      exact ⟨z, hz⟩
    exists_eq := fun x => by
      rcases hu.ge (mem_univ (e.symm x)) with ⟨p, hp⟩ | hx
      · exact Or.inl ⟨p, (congrArg e hp).trans (e.apply_symm_apply x)⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact Or.inr ⟨i, hG i ▸ ⟨_, hi, e.apply_symm_apply x⟩⟩
    angle := ⟨A ∘ e.symm, by fun_prop⟩
    angle_fibre := hA1
    retract := fun i => ⟨R i ∘ e.symm, by fun_prop⟩
    retract_piece := fun i => ?_
    retract_boundary := fun i p => ?_
    retract_circle := fun i j hij => ?_ }⟩
  · convert ContinuousMap.Homotopic.refl _
    refine ContinuousMap.ext fun x => ?_
    exact ((hR2 i ((e' i).symm x)).trans (by rw [(e' i).apply_symm_apply])).symm
  · have h1 := hR1 i (⟨p.1, (standardPattern n).coe_mem_domain p.1⟩, p.2)
    rwa [hfo, hg1] at h1
  · obtain ⟨γ⟩ := PathConnectedSpace.joined
      (g i ⟨_, (standardPattern n).circle_mem_domain j 1⟩) 1
    refine ⟨⟨⟨fun q => T i (γ q.1, q.2.2), by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
    · change T i (γ 0, p.2) = R i (f (_, p.2))
      rw [γ.source, hR1, hg3 i j hij.symm p.1]
    · change T i (γ 1, p.2) = R i (h.boundaryPoint (1, p.2))
      rw [← hfo, hR1, hg1, γ.target]

/-- A homeomorphism of exteriors carries the boundary torus to the boundary torus. -/
theorem exists_coord {τ σ : SolidTorus → SphereThree} (hτ : IsTube τ) (hσ : IsTube σ)
    (e : knotExterior τ ≃ₜ knotExterior σ) :
    ∃ q : Torus ≃ₜ Torus, ∀ p, e (hτ.exteriorTorusMap p) = hσ.exteriorTorusMap (q p) := by
  have h0 : Canon.manifoldInterior 3 SphereThree = univ :=
    Canon.manifoldInterior_eq_univ_of_chartedSpace
  have h1 : range (e ∘ hτ.exteriorTorusMap) = range hσ.exteriorTorusMap := by
    rw [range_comp]
    exact (congrArg (e '' ·) (hτ.manifoldBoundary_knotExterior h0)).symm.trans
      ((Canon.image_manifoldBoundary e).trans (hσ.manifoldBoundary_knotExterior h0))
  have h2 : IsEmbedding hσ.exteriorTorusMap :=
    (hσ.exteriorTorusMap.continuous.isClosedEmbedding hσ.injective_exteriorTorusMap).isEmbedding
  have h3 : IsEmbedding (e ∘ hτ.exteriorTorusMap) := e.isEmbedding.comp
    (hτ.exteriorTorusMap.continuous.isClosedEmbedding hτ.injective_exteriorTorusMap).isEmbedding
  let r := h3.toHomeomorph.trans (.setCongr h1)
  exact ⟨r.trans h2.toHomeomorph.symm, fun p =>
    (congrArg Subtype.val (h2.toHomeomorph.apply_symm_apply (r p))).symm⟩

/-- **Models are splittings.**  The exterior of a knot has a model with copies of the exteriors of
some tubes exactly when it has an official splitting whose summands have these exteriors, with
framings such that the meridian angle extends to them. -/
theorem nonempty_model_iff (h : IsOrientedNeighbourhood k ν)
    {σ : Fin n → SolidTorus → SphereThree} (hσ : ∀ i, IsTube (σ i)) :
    Nonempty (Model (isTube_tube h.isOpenEmbedding) σ hσ) ↔
      ∃ (K : Fin n → Circle → SphereThree) (μ : Fin n → Circle × ℂ → SphereThree)
        (hμ : ∀ i, IsOrientedNeighbourhood (K i) (μ i)), Nonempty (CompositeSplitting h hμ) ∧
          ∀ i, Nonempty (knotExterior (σ i) ≃ₜ neighbourhoodExterior (μ i)) ∧
            ∃ ψ : C(neighbourhoodExterior (μ i), Circle),
              ∀ p, ψ ((hμ i).boundaryPoint p) = p.2 := by
  refine ⟨fun ⟨𝔐⟩ => exists_splitting h 𝔐, fun ⟨K, μ, hμ, ⟨S⟩, hS⟩ => ?_⟩
  choose e ψ hψ using hS
  choose q hq using fun i => exists_coord (isTube_tube (hμ i).isOpenEmbedding) (hσ i)
    ((exteriorHomeomorph (μ i)).symm.trans (e i).some.symm)
  exact nonempty_model S ψ hψ hσ (fun i => (e i).some.symm) q hq

/-- Every tube has the models of an official neighbourhood. -/
theorem exists_nonempty_model_iff {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    ∃ (k : Circle → SphereThree) (ν : Circle × ℂ → SphereThree) (h : IsOrientedNeighbourhood k ν),
      ∀ {ι : Type} {σ : ι → SolidTorus → SphereThree} (hσ : ∀ i, IsTube (σ i)),
        Nonempty (Model hτ σ hσ) ↔ Nonempty (Model (isTube_tube h.isOpenEmbedding) σ hσ) := by
  obtain ⟨f, hf, hτf⟩ := id hτ
  obtain rfl : τ = tube f := funext hτf
  obtain ⟨ρ, hρ⟩ := exists_isOrientedNeighbourhood hf
  let e : knotExterior (tube f) ≃ₜ knotExterior (tube (ρ ∘ f)) := (exteriorHomeomorph f).symm.trans
    ((ρ.subtype (mem_exterior_comp ρ)).trans (exteriorHomeomorph (ρ ∘ f)))
  have he (p) : e (hτ.exteriorTorusMap p) =
      (isTube_tube hρ.isOpenEmbedding).exteriorTorusMap p := rfl
  exact ⟨_, _, hρ, fun hσ => ⟨fun ⟨𝔐⟩ => ⟨𝔐.map e he⟩, fun ⟨𝔐⟩ => ⟨𝔐.map e.symm fun p => by
    rw [← he, e.symm_apply_apply]⟩⟩⟩

end Published3.Links.CompositeExterior
