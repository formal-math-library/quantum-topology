import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Checks.FundamentalOrientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.OrientationPullback
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.Published3.TopManifold.OrientationPullback

/-!
# Orientations on chains and their pull-backs

In the proofs an orientation of a manifold is a relation between integral singular chains and
points, which says that a chain represents the orientation at a point.  Officially it is a family
of generators of the local homology.  Each official orientation gives such a relation, and on a
manifold of positive dimension these relations are the orientations of the proofs.  The pull-back of
an orientation along a local homeomorphism is the same for both.

## Main results

* `Published3.Links.ChainOrientation.isOrientation_iff`: the orientations of the proofs are the
  official ones.
* `Published3.Links.ChainOrientation.pullbackOrientation_represents`: the two pull-backs agree.
-/

open AlgebraicTopology Set TopManifold

noncomputable section

namespace Published3.Links.ChainOrientation

variable {N M : Type} [TopologicalSpace N] [TopologicalSpace M] {n : ℕ}

/-- The chain `z` **represents the orientation `μ`** at the point `x`: its boundary misses `x`, and
its class in the local homology at `x` is the value of `μ`. -/
def Represents (μ : ROrientation ℤ n M) (z : singularChain M n) (x : M) : Prop :=
  singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) ∧
    relChainClass {x}ᶜ n z = (μ.toFun x).val

/-- A chain that is homologous to a cycle modulo a subset is a cycle modulo it. -/
theorem boundary_mem {S : Set M} {z z' : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M S (n - 1)) (h : HomologousRel S z z') :
    singularChainBoundary M n z' ∈ singularChainsIn M S (n - 1) := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h0 : singularChainBoundary M n (singularChainBoundary M (n + 1) w) = 0 := by
    cases n with
    | zero => rfl
    | succ m => exact singularChainBoundary_singularChainBoundary m w
  rw [hw, map_sub, map_sub, sub_sub, sub_eq_zero] at h0
  rw [h0]
  exact Submodule.add_mem _ hz (singularChainBoundary_mem_singularChainsIn hu)

/-- A chain that is homologous at `x` to a chain that represents an orientation represents it. -/
theorem Represents.of_homologousRel {μ : ROrientation ℤ n M} {z z' : singularChain M n} {x : M}
    (hz : Represents μ z x) (h : HomologousRel {x}ᶜ z z') : Represents μ z' x :=
  ⟨boundary_mem hz.1 h, (relChainClass_eq_of_homologousRel hz.1 h).symm.trans hz.2⟩

/-- Every class of the homology modulo a subset is the class of a chain. -/
theorem exists_relChainClass (S : Set M)
    (κ : relativeHomology ℤ (univ : Set M) S (subset_univ S) n) :
    ∃ z : singularChain M n, singularChainBoundary M n z ∈ singularChainsIn M S (n - 1) ∧
      relChainClass S n z = κ := by
  cases n with
  | succ d => exact exists_relChainClass_eq S d κ
  | zero =>
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 0 κ
    obtain ⟨z, rfl⟩ := toRelativeChain_surjective S 0 x
    exact ⟨z, Submodule.zero_mem _, rfl⟩

/-- Different orientations are represented by different chains. -/
theorem represents_injective : Function.Injective (Represents (M := M) (n := n)) := by
  intro μ μ' h
  have hx : μ.toFun = μ'.toFun := funext fun x => by
    obtain ⟨z, hz, hzμ⟩ := exists_relChainClass {x}ᶜ (μ.toFun x).val
    have h' : Represents μ' z x := h ▸ ⟨hz, hzμ⟩
    have hv : (μ.toFun x).val = (μ'.toFun x).val := hzμ.symm.trans h'.2
    generalize μ.toFun x = a at hv
    generalize μ'.toFun x = b at hv
    cases a
    cases b
    congr
  cases μ
  cases μ'
  congr

/-- If the image of a chain under an injective map misses the image of a point, the chain misses the
point. -/
theorem mem_compl_singleton_of_push {f : C(N, M)} (hf : Function.Injective f) {x : N}
    {c : singularChain N n} (h : singularChainPush n f c ∈ singularChainsIn M {f x}ᶜ n) :
    c ∈ singularChainsIn N {x}ᶜ n := by
  refine mem_singularChainsIn_of_singularChainPush_mem hf (singularChainsIn_mono ?_ _
    (mem_singularChainsIn_inter h (singularChainPush_mem_singularChainsIn_of_forall n f
      (fun y => mem_range_self y) c)))
  rintro _ ⟨hy, y, rfl⟩
  exact ⟨y, fun h => hy (congrArg f h), rfl⟩

/-- A chain in an open set on which the local homeomorphism `p` is injective represents the
pull-back of `μ` at a point exactly when its image represents `μ` at the image of the point. -/
theorem represents_pullbackOrientation_iff [T3Space M] {p : C(N, M)} (hp : IsLocalHomeomorph p)
    (μ : ROrientation ℤ n M) {V : Set N} (hV : IsOpen V) (hi : InjOn p V) (y : V)
    (d : singularChain V n) :
    Represents (pullbackOrientation hp μ)
        (singularChainPush n ((ContinuousMap.id N).restrict V) d) y ↔
      Represents μ (singularChainPush n (p.comp ((ContinuousMap.id N).restrict V)) d) (p y) := by
  let ι : C(V, N) := (ContinuousMap.id N).restrict V
  have hι : Function.Injective ι := Subtype.val_injective
  have hpι : Function.Injective (p.comp ι) := injOn_iff_injective.1 hi
  have hc {Z : Type} [TopologicalSpace Z] {f : C(V, Z)} (hf : Function.Injective f) :
      MapsTo f {y}ᶜ {f y}ᶜ := fun _ hx h => hx (hf h)
  have h1 {Z : Type} [TopologicalSpace Z] {f : C(V, Z)} (hf : Function.Injective f) :
      singularChainBoundary Z n (singularChainPush n f d) ∈ singularChainsIn Z {f y}ᶜ (n - 1) ↔
        singularChainBoundary V n d ∈ singularChainsIn V {y}ᶜ (n - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact ⟨mem_compl_singleton_of_push hf, singularChainPush_mem_singularChainsIn _ f (hc hf)⟩
  have h2 (hd : singularChainBoundary V n d ∈ singularChainsIn V {y}ᶜ (n - 1)) :
      relChainClass {(y : N)}ᶜ n (singularChainPush n ι d) =
          ((pullbackOrientation hp μ).toFun y).val ↔
        relChainClass {p y}ᶜ n (singularChainPush n (p.comp ι) d) = (μ.toFun (p y)).val := by
    have e1 := map_relChainClass ι (hc hι) hd
    have e2 := map_relChainClass (p.comp ι) (hc hpι) hd
    refine (iff_of_eq (congrArg (· = _) e1.symm)).trans
      (Iff.trans ?_ (iff_of_eq (congrArg (· = _) e2)))
    exact (LinearEquiv.eq_symm_apply _).trans
      (iff_of_eq (congrArg (· = _) (localHomologyEquiv_map ℤ hp hV hi y n _)))
  exact ⟨fun h => ⟨(h1 hpι).2 ((h1 hι).1 h.1), (h2 ((h1 hι).1 h.1)).1 h.2⟩,
    fun h => ⟨(h1 hι).2 ((h1 hpι).1 h.1), (h2 ((h1 hpι).1 h.1)).2 h.2⟩⟩

/-- **The pull-back of an orientation.** Along a local homeomorphism, the pull-back of an
orientation in the sense of the proofs, as a relation between chains and points, is its official
pull-back. -/
theorem pullbackOrientation_represents [T3Space M] {p : C(N, M)} (hp : IsLocalHomeomorph p)
    (μ : ROrientation ℤ n M) :
    FurtherProofs.RationalSurgery.AlgebraicTopology.pullbackOrientation p (Represents μ) =
      Represents (pullbackOrientation hp μ) := by
  funext z y
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨V, hV, hy, hi, _, ⟨d, rfl⟩, hzz, h⟩
    refine Represents.of_homologousRel
      ((represents_pullbackOrientation_iff hp μ hV hi ⟨y, hy⟩ d).2 ?_) hzz.symm
    rw [singularChainPush_comp]
    exact h
  · have := t1Space_of_isLocalHomeomorph hp
    obtain ⟨V, hV, hy, hi⟩ := exists_isOpen_injOn hp y
    lift y to V using hy
    let ι : C(V, N) := (ContinuousMap.id N).restrict V
    have hι : MapsTo ι {y}ᶜ {(y : N)}ᶜ := fun _ hx h => hx (Subtype.ext h)
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : V → N)
      hV.isOpenEmbedding_subtypeVal y n).2 (relChainClass {(y : N)}ᶜ n z)
    obtain ⟨d, hd, rfl⟩ := exists_relChainClass (M := V) {y}ᶜ α
    have hb : singularChainBoundary N n (singularChainPush n ι d) ∈
        singularChainsIn N {(y : N)}ᶜ (n - 1) := by
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ ι hι hd
    have hc := (map_relChainClass ι hι hd).symm.trans hα
    refine ⟨V, hV, y.2, hi, singularChainPush n ι d, ⟨d, rfl⟩,
      Checks.FundamentalOrientation.homologousRel_of_relChainClass_eq h.1 hb hc.symm, ?_⟩
    rw [← singularChainPush_comp]
    exact (represents_pullbackOrientation_iff hp μ hV hi y d).1 ⟨hb, hc.trans h.2⟩

variable {d : ℕ} {O : singularChain M (d + 1) → M → Prop}

/-- The class of a chain that represents an orientation on chains at a point generates the local
homology there. -/
theorem span_relChainClass_eq_top [T2Space M] (hO : IsOrientation O) {z : singularChain M (d + 1)}
    {x : M} (hb : singularChainBoundary M (d + 1) z ∈ singularChainsIn M {x}ᶜ d) (hz : O z x) :
    Submodule.span ℤ {relChainClass {x}ᶜ (d + 1) z} = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq {x}ᶜ d κ
  obtain ⟨m, hm⟩ := hO.exists_homologousRel_zsmul d.succ_ne_zero hz c hc
  have h1 := relChainClass_eq_of_homologousRel (n := d + 1) hc hm
  have h2 := relChainClass_zsmul (n := d + 1) hb m
  rw [h1, h2]
  exact zsmul_mem (Submodule.mem_span_singleton_self _) m

/-- Every orientation on chains is represented by an orientation. -/
theorem exists_eq_represents [T2Space M] (hO : IsOrientation O) :
    ∃ μ : ROrientation ℤ (d + 1) M, O = Represents μ := by
  choose N hN c hc hcO using hO.exists_nhds
  have hcx (x : M) : O (c x) x := hcO x x (mem_of_mem_nhds (hN x))
  have hb (x : M) : singularChainBoundary M (d + 1) (c x) ∈ singularChainsIn M {x}ᶜ d :=
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_of_mem_nhds (hN x)))) _
      (hc x)
  have hspan (x : M) := span_relChainClass_eq_top hO (hb x) (hcx x)
  refine ⟨⟨fun x => ⟨relChainClass {x}ᶜ (d + 1) (c x), hspan x⟩, fun x => ?_⟩, ?_⟩
  · obtain ⟨U, hU, hUo, hx⟩ := mem_nhds_iff.1 (hN x)
    have h (y : M) (hy : y ∈ U) :
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) (d + 1)).hom
          (relChainClass Uᶜ (d + 1) (c x)) = relChainClass {y}ᶜ (d + 1) (c y) :=
      (restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hy)
        (singularChainsIn_mono (compl_subset_compl.2 hU) _ (hc x))).trans
        (relChainClass_eq_of_homologousRel (n := d + 1)
          (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 (hU hy))) _ (hc x))
          (hO.homologousRel (hcO x y (hU hy)) (hcx y)))
    exact ⟨U, hUo, hx, relChainClass Uᶜ (d + 1) (c x), fun y hy => by rw [h y hy]; exact hspan y, h⟩
  · funext z x
    refine propext ⟨fun hz => ?_, fun hz => hO.of_homologousRel (hcx x)
      (homologousRel_of_relChainClass_eq (hb x) hz.1 hz.2.symm)⟩
    exact Represents.of_homologousRel ⟨hb x, rfl⟩ (hO.homologousRel (hcx x) hz)

/-- **Orientations on chains.**  On a manifold of positive dimension, a relation between chains and
points is an orientation in the sense of the proofs exactly when it says that a chain represents a
certain official orientation, and this orientation is unique. -/
theorem isOrientation_iff [T2Space M]
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (d + 1))), x ∈ e.source) :
    IsOrientation O ↔ ∃! μ : ROrientation ℤ (d + 1) M, O = Represents μ := by
  constructor
  · intro hO
    obtain ⟨μ, rfl⟩ := exists_eq_represents hO
    exact ⟨μ, rfl, fun μ' h => represents_injective h.symm⟩
  · rintro ⟨μ, rfl, -⟩
    obtain ⟨O, hO, h⟩ := exists_isOrientation_of_isLocallyConsistent hM
      (fun x => (μ.toFun x).span_eq_top) fun x => (μ.locally_consistent x).imp fun _ h =>
        ⟨h.1, h.2.1, h.2.2.imp fun _ h => h.2⟩
    rwa [show Represents μ = O from funext fun z => funext fun x => propext (h z x).symm]

end Published3.Links.ChainOrientation
